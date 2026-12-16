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
      let Some((entry, is_sret)) = expiry(ix, func) else {
         return Err(format!("build expiry state: failed to match tail at {:#x}", func.start));
      };
      if is_sret {
         sret_count += 1;
      } else {
         reg_count += 1;
      }
      found.push(entry);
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

fn expiry(ix: &Index<'_>, func: &Func<'_>) -> Option<(BuildExpiry, bool)> {
   let steps = func.steps();
   if !holds(&steps, EXPIRY) || !holds(&steps, NAG) {
      return None;
   }
   let slot = ix.isa.slot()?;
   let mut tails: Vec<(usize, bool)> = Vec::new();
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
         tails.push((at, true));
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
      }) => Some((*reg, at + usize::from(*len))),
      _ => None,
   };
   if tails.is_empty()
      && let Some((zreg, _)) = entry_zero
   {
      for (at, step) in steps.iter().enumerate() {
         if matches!(
            step.op,
            Op::Store {
               value: Value::Reg(stored),
               base,
               offset: 0,
               size: 4,
            } if base == slot && stored == zreg
         ) {
            tails.push((at, false));
         }
      }
   }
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
   if let Some((site, tail, len)) = tails
      .into_iter()
      .find_map(|(at, proven)| tail(ix, &steps, at, proven, slot, zero, frame, entry_zero))
   {
      return Some((
         BuildExpiry {
            state: site.unwrap_or(func.start),
            tail,
            len,
         },
         true,
      ));
   }
   in_register().map(|(site, tail, len)| {
      (
         BuildExpiry {
            state: site.unwrap_or(func.start),
            tail,
            len,
         },
         false,
      )
   })
}

/// The tail around the zero store at `steps[at]`: the zeroing of its register
/// right before it unless it stores the zero register, then nothing but
/// moving the slot into the return register until the return. With a branch
/// right before it and no other control flow ahead of that, the entry falls
/// through to it with the register zeroed, so the tail is written over the
/// branch, the site returned first. When `proven` is false (entry-zero
/// fallback), only the site right after `entry_zero` is used.
#[expect(clippy::too_many_arguments)]
fn tail(
   ix: &Index<'_>,
   steps: &[Step],
   at: usize,
   proven: bool,
   slot: u8,
   zero: Option<u8>,
   frame: usize,
   entry_zero: Option<(u8, usize)>,
) -> Option<(Option<usize>, usize, usize)> {
   let straight = |head: &[Step]| {
      !head
         .iter()
         .any(|step| matches!(step.op, Op::Branch(_) | Op::Jump(_) | Op::Call(_) | Op::Ret))
   };
   let (site, start) = if proven {
      match (at.checked_sub(1).map(|before| steps[before].op), steps[at].op) {
         (_, Op::Store { value: Value::Imm(0), .. }) => (None, at),
         (_, Op::Store { value: Value::Reg(stored), .. }) if zero == Some(stored) => (None, at),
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
   } else {
      match (steps[at].op, entry_zero) {
         (Op::Store { value: Value::Reg(stored), .. }, Some((zreg, site)))
            if zreg == stored =>
         {
            (Some(site), at)
         },
         _ => return None,
      }
   };
   let after = steps.get(at + 1..)?;
   let ret = after.iter().position(|step| step.op == Op::Ret)?;
   let body = match after[..ret] {
      ref slice if frame > 0 && slice.last().is_some_and(|s| ix.image.read(s.at, 1) == Some(&[0x5D][..])) => {
         &slice[..slice.len() - 1]
      },
      ref slice => slice,
   };
   let moves_slot = body
      .iter()
      .all(|step| matches!(step.op, Op::Move { dst: 0, src } if src == slot));
   if body.len() > 1 || !moves_slot {
      return None;
   }
   let site = if frame > 0 && site.is_none() {
      Some(steps[frame - 1].at + usize::from(steps[frame - 1].len))
   } else {
      site
   };
   let end = after[ret].at + usize::from(after[ret].len);
   Some((site, steps[start].at, end - steps[start].at))
}
