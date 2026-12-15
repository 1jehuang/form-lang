import FormLang.Architecture.ServicePlatformOnlineDispatch
import FormLang.Architecture.ServicePlatformReplayCache

namespace FormLang.Architecture.ServicePlatformReplayPaid
open BootSerialReturn (S)
open ServicePlatformReplayCache (ranges shareState bytes words)
open ServicePlatformFrontStep (start)
open ServicePlatformSettleDispatch (dest)

private def following := [(0x100640,10),(0x117000,394),(0x101010,12),(0x100d90,5)]

private def windows := [(0x100223,0x1ea),(0x10050b,0x140),(0x101010,52)]

-- Reset stores deepen the live memory chain. Refresh only its instruction
-- words on periodic loop edges (R11 counts remaining words), then the
-- downstream windows at RET. Neither trigger depends on guessed step counts.
private def refresh (pc : Nat) (t : S) : S :=
  if pc = 0x100d13 ∧ t.pc = 0x100521 then {t with x := (shareState t.x following).val}
  else if pc = 0x100d04 ∧ t.x.r 11 % 16 = 0 then
    {t with x := (shareState t.x [(0x100cb0,14)]).val}
  else t

private theorem refresh_eq (pc : Nat) (t : S) : refresh pc t = t := by
  simp [refresh, words]

private def step (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (s : S) : Option S :=
  (ServicePlatformSettleDispatchRun.step lsr m s).map (refresh s.pc)

private theorem step_eq (lsr : Nat → Nat) (m : BootByteWalk.Bytes) :
    step lsr m = ServicePlatformSettleDispatchRun.step lsr m := by
  funext s
  unfold step
  cases ServicePlatformSettleDispatchRun.step lsr m s <;> simp [refresh_eq]

def accept (lsr : Nat → Nat) (i : Bool) (m : BootByteWalk.Bytes) (x : Backend.X64.XSt)
    (fuel : Nat) : Option S := do
  let b := ranges m windows
  let y := shareState x ((0x100cb0,14) :: following)
  let u ← ServicePlatformHandlerRun.run (step lsr b.val) fuel (start y.val)
  guard (u.pc = dest i)
  return u

theorem exact (lsr : Nat → Nat) (i : Bool) (m : BootByteWalk.Bytes) (x : Backend.X64.XSt)
    (fuel : Nat) : accept lsr i m x fuel = ServicePlatformPaidRun.accept lsr i m x fuel := by
  simp only [accept, bytes, words, step_eq, ServicePlatformPaidRun.accept,
    ServicePlatformSettleDispatchRun.run]

/-- Stop at the actual selected dispatcher PC, not at a predicted cut. -/
def untilPC (lsr : Nat → Nat) (i : Bool) (m : BootByteWalk.Bytes) (x : Backend.X64.XSt)
    (fuel : Nat) : Option (S × Nat) :=
  let b := ranges m windows
  let y := shareState x ((0x100cb0,14) :: following)
  ServicePlatformOnlineStop.seek (step lsr b.val) (fun u => u.pc == dest i) fuel (start y.val)

theorem until_eq (lsr i m x fuel) :
    untilPC lsr i m x fuel = ServicePlatformOnlineDispatch.accept lsr i m x fuel := by
  simp only [untilPC, ServicePlatformOnlineDispatch.accept, bytes, words, step_eq]

#print axioms exact
#print axioms until_eq
end FormLang.Architecture.ServicePlatformReplayPaid
