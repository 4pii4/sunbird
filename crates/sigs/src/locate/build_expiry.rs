//! The build-expiry killswitch: `types-foundation`'s `build_expiry` state,
//! the one answer every consumer of the build stamp reads.
//!
//! From the connection that drops the socket once the stamp is 14 days old
//! to the "This build expires in 7 days" nag and the "Build expired"
//! screen.

use crate::{
   Found,
   index::{
      Func,
      Index,
      Isa,
      Op,
      Step,
      Value,
      flow::{
         self,
         Val,
      },
   },
   locate::x86_frame,
};

/// 14 days in milliseconds, added to the build stamp for the expiry instant.
const EXPIRY: u64 = 14 * 86_400_000;
/// 7 days in milliseconds, when the nag starts.
const NAG: u64 = 7 * 86_400_000;
/// The release channel the function dispatches on first, `+0x11` or `+0x12`
/// on the newer struct.
const CHANNEL: [isize; 2] = [0x11, 0x12];
/// How far into the function the channel compare sits: x86 tests alpha (3)
/// or ranges over the channels, arm64 walks 1, 2 and 3.
const OPENING: usize = 8;

/// `build_expiry`'s state function and its own "not expiring" tail.
#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct BuildExpiry {
   /// Where the runtime writes the tail: the function's entry, or the branch
   /// in a straight-line head that zeroes the tag and skips the tail.
   pub state: usize,
   /// Where the tail storing the "not expiring" tag and returning starts. It
   /// reads nothing relative to where it runs, so its bytes work at `state`.
   pub tail:  usize,
   pub len:   usize,
}

#[derive(Clone, Copy)]
enum Form {
   Sret,
   InRegister,
}

struct Located {
   entry: BuildExpiry,
   form:  Form,
}

#[derive(Clone, Copy)]
enum ZeroProof {
   Proven,
   EntryZero,
}

struct TailCtx<'a> {
   ix:         &'a Index<'a>,
   steps:      &'a [Step],
   slot:       u8,
   zero:       Option<u8>,
   frame:      usize,
   entry_zero: Option<(u8, usize)>,
}

/// Finds [`BuildExpiry`] among what the functions panicking in
/// `build_expiry.rs` call, two calls deep.
///
/// Discord compiles two functions from `build_expiry`: an in-register
/// enforcement check and an `sret` status builder used by UI banners. Both
/// open on a compare of the release channel, hold the 14- and 7-day
/// constants, and end one arm storing the zero tag through the return slot
/// (or zeroing the return register) and returning: that arm is the tail the
/// rewrite copies to its entry, read from the shipped code rather than
/// assumed. Windows 0.1.0.2383 zeroes the tag on entry and branches past the
/// tail, so there the tail goes over that branch.
pub fn state(ix: &Index<'_>) -> Found<Vec<BuildExpiry>> {
   let callees = |func: &Func<'_>| {
      func
         .calls()
         .into_iter()
         .filter_map(|callee| ix.function(callee).filter(|func| func.start == callee))
         .collect::<Vec<_>>()
   };
   let mut near = ix
      .source("build_expiry.rs")
      .iter()
      .flat_map(callees)
      .collect::<Vec<_>>();
   near.extend(near.iter().flat_map(callees).collect::<Vec<_>>());
   // 101056 calls the state only beside its in-register twin, from functions
   // that no longer panic in `build_expiry.rs`.
   let beside = near
      .iter()
      .filter(|func| holds(&func.steps(), EXPIRY) && holds(&func.steps(), NAG))
      .flat_map(|func| func.callers().iter().flat_map(callees).collect::<Vec<_>>())
      .collect::<Vec<_>>();
   near.extend(beside);
   near.sort_unstable_by_key(|func| func.start);
   near.dedup_by_key(|func| func.start);
   let candidates = near
      .iter()
      .filter(|func| {
         let steps = func.steps();
         opens(&func.head(OPENING)) && holds(&steps, EXPIRY) && holds(&steps, NAG)
      })
      .collect::<Vec<_>>();
   let mut found = Vec::with_capacity(candidates.len());
   let mut sret_count = 0usize;
   let mut reg_count = 0usize;
   for func in &candidates {
      let Some(located) = expiry(ix, func) else {
         return Err(format!("build expiry state: failed to match tail at {:#x}", func.start));
      };
      match located.form {
         Form::Sret => sret_count += 1,
         Form::InRegister => reg_count += 1,
      }
      found.push(located.entry);
   }
   match (found.len(), sret_count, reg_count) {
      (1, _, _) | (2, 1, 1) => Ok(found),
      _ => Err(format!(
         "build expiry state matched {} times ({sret_count} sret, {reg_count} in-register)",
         found.len()
      )),
   }
}

/// A one-byte load of the channel, then a compare on it, or a compare of
/// the channel in place.
fn opens(head: &[Step]) -> bool {
   if head.iter().any(
      |step| matches!(step.op, Op::CmpMem { offset, size: 1, .. } if CHANNEL.contains(&offset)),
   ) {
      return true;
   }
   let Some(load) = head.iter().position(|step| {
      matches!(step.op, Op::Load { offset, size: 1, .. } if CHANNEL.contains(&offset))
   }) else {
      return false;
   };
   head[load..]
      .iter()
      .any(|step| matches!(step.op, Op::Cmp { .. }))
}

/// Whether `steps` hold `want`. x86 adds the 14 days to a register and
/// compares with the 7; arm64 builds both with `mov` and `movk`.
fn holds(steps: &[Step], want: u64) -> bool {
   steps.iter().any(|step| {
      match step.op {
         Op::Imm { value, .. } | Op::Cmp { value, .. } => value == want,
         Op::Offset { offset, .. } => u64::try_from(offset).is_ok_and(|offset| offset == want),
         _ => false,
      }
   })
}

fn expiry(ix: &Index<'_>, func: &Func<'_>) -> Option<Located> {
   let steps = func.steps();
   if !holds(&steps, EXPIRY) || !holds(&steps, NAG) {
      return None;
   }
   let slot = ix.isa.slot()?;
   let mut proven_tails = Vec::new();
   flow::walk(ix.isa, &steps, |at, step, regs| {
      let zero = match step.op {
         Op::Store {
            value,
            base,
            offset: 0,
            size: 4,
         } if base == slot => {
            match value {
               Value::Imm(value) => value == 0,
               Value::Reg(reg) => {
                  ix.isa.zero() == Some(reg) || regs[usize::from(reg)] == Val::Imm(0)
               },
            }
         },
         _ => false,
      };
      if zero {
         proven_tails.push(at);
      }
   });
   let zero = ix.isa.zero();
   // Linux x86-64 0.1.0.2334 returns the state in registers: zeroing the
   // return register and returning is the tail. macOS x86-64 keeps frame
   // pointers, so its tail pops rbp and goes after the entry's frame setup.
   let frame = match ix.isa {
      Isa::X86_64 { .. } => x86_frame(ix, &steps),
      _ => 0,
   };
   let entry_zero = match steps.get(frame) {
      Some(Step {
         op: Op::Imm { reg, value: 0 },
         at,
         len,
         ..
      }) if full_width_zero(ix, *at, usize::from(*len)) => Some((*reg, at + usize::from(*len))),
      _ => None,
   };
   let ctx = TailCtx {
      ix,
      steps: &steps,
      slot,
      zero,
      frame,
      entry_zero,
   };
   let entry_zero_tail = || {
      let (zreg, _) = entry_zero?;
      steps.iter().enumerate().find_map(|(at, step)| {
         matches!(
            step.op,
            Op::Store {
               value: Value::Reg(stored),
               base,
               offset: 0,
               size: 4,
            } if base == slot && stored == zreg
         )
         .then(|| tail(&ctx, at, ZeroProof::EntryZero))
         .flatten()
      })
   };
   let in_register = || {
      if frame > 0 {
         let site = steps[frame - 1].at + usize::from(steps[frame - 1].len);
         return steps.windows(3).find_map(|three| {
            (three[0].op == (Op::Imm { reg: 0, value: 0 })
               && ix.image.read(three[1].at, 1) == Some(&[0x5D][..])
               && three[2].op == Op::Ret)
               .then(|| {
                  let len = three.iter().map(|step| usize::from(step.len)).sum();
                  (Some(site), three[0].at, len)
               })
         });
      }
      steps.windows(2).find_map(|pair| {
         matches!((pair[0].op, pair[1].op), (Op::Imm { reg: 0, value: 0 }, Op::Ret))
            .then(|| (None, pair[0].at, usize::from(pair[0].len) + usize::from(pair[1].len)))
      })
   };
   if let Some((site, tail, len)) = proven_tails
      .into_iter()
      .find_map(|at| tail(&ctx, at, ZeroProof::Proven))
      .or_else(entry_zero_tail)
   {
      return Some(Located {
         entry: BuildExpiry {
            state: site.unwrap_or(func.start),
            tail,
            len,
         },
         form:  Form::Sret,
      });
   }
   in_register().map(|(site, tail, len)| {
      Located {
         entry: BuildExpiry {
            state: site.unwrap_or(func.start),
            tail,
            len,
         },
         form:  Form::InRegister,
      }
   })
}

/// The tail around the zero store at `ctx.steps[at]`: the zeroing of its
/// register right before it unless it stores the zero register, then nothing
/// but moving the slot into the return register until the return. With a
/// branch right before it and no other control flow ahead of that, the entry
/// falls through to it with the register zeroed, so the tail is written over
/// the branch, the site returned first. When `proof` is
/// [`ZeroProof::EntryZero`], only the site right after `entry_zero` is used.
fn tail(
   ctx: &TailCtx<'_>,
   at: usize,
   proof: ZeroProof,
) -> Option<(Option<usize>, usize, usize)> {
   let steps = ctx.steps;
   let straight = |head: &[Step]| {
      !head
         .iter()
         .any(|step| matches!(step.op, Op::Branch(_) | Op::Jump(_) | Op::Call(_) | Op::Ret))
   };
   let (site, start) = match proof {
      ZeroProof::Proven => {
         match (at.checked_sub(1).map(|before| steps[before].op), steps[at].op) {
            (_, Op::Store { value: Value::Imm(0), .. }) => (None, at),
            (_, Op::Store { value: Value::Reg(stored), .. })
               if ctx.zero == Some(stored) =>
            {
               (None, at)
            },
            (Some(Op::Imm { reg, value: 0 }), Op::Store { value: Value::Reg(stored), .. })
               if reg == stored =>
            {
               (None, at - 1)
            },
            // `expiry` only passes stores of a register holding zero.
            (Some(Op::Branch(_)), Op::Store { .. }) if straight(&steps[..at - 1]) => {
               (Some(steps[at - 1].at), at)
            },
            _ => return None,
         }
      },
      ZeroProof::EntryZero => {
         match (steps[at].op, ctx.entry_zero) {
            (Op::Store { value: Value::Reg(stored), .. }, Some((zreg, site)))
               if zreg == stored =>
            {
               (Some(site), at)
            },
            _ => return None,
         }
      },
   };
   let after = steps.get(at + 1..)?;
   let ret = after.iter().position(|step| step.op == Op::Ret)?;
   let has_pop = ctx.frame > 0
      && after[..ret]
         .last()
         .is_some_and(|s| ctx.ix.image.read(s.at, 1) == Some(&[0x5D][..]));
   let body = if has_pop {
      &after[..ret - 1]
   } else {
      &after[..ret]
   };
   let moves_slot = body
      .iter()
      .all(|step| matches!(step.op, Op::Move { dst: 0, src } if src == ctx.slot));
   if body.len() > 1 || !moves_slot {
      return None;
   }
   let site = match (ctx.frame > 0, has_pop, site) {
      (true, true, None) => Some(steps[ctx.frame - 1].at + usize::from(steps[ctx.frame - 1].len)),
      (true, false, Some(_)) => return None,
      _ => site,
   };
   let end = after[ret].at + usize::from(after[ret].len);
   Some((site, steps[start].at, end - steps[start].at))
}

/// Ensures an `Op::Imm { value: 0 }` writes the full 32/64-bit register,
/// rejecting x86 8-bit and 16-bit partial-register zeroing (`xor al, al`, etc.).
fn full_width_zero(ix: &Index<'_>, at: usize, len: usize) -> bool {
   if !matches!(ix.isa, Isa::X86_64 { .. }) {
      return true;
   }
   let Some(bytes) = ix.image.read(at, len) else {
      return false;
   };
   let op = match bytes.first().copied() {
      Some(0x66) => return false,
      Some(b) if (0x40..=0x4f).contains(&b) => bytes.get(1).copied(),
      b => b,
   };
   matches!(op, Some(0x31 | 0x33 | 0xb8..=0xbf | 0xc7))
}
