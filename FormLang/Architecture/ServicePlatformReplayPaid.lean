import FormLang.Architecture.ServicePlatformPaidRun
import FormLang.Architecture.ServicePlatformReplayCache

namespace FormLang.Architecture.ServicePlatformReplayPaid
open BootSerialReturn (S)
open ServicePlatformReplayCache (ranges shareState bytes words)
open ServicePlatformFrontStep (start)
open ServicePlatformSettleDispatch (dest)

private def following := [(0x100640,10),(0x117000,394),(0x101010,12),(0x100d90,5)]

-- Reset stores deepen the live memory chain. Refresh just its instruction
-- words periodically, then the downstream windows on the return edge.
private def refresh (pc remaining : Nat) (t : S) : S :=
  if 0x100cb0 ≤ pc ∧ pc < 0x100d14 then
    if t.pc = 0x100521 then {t with x := (shareState t.x following).val}
    else if remaining % 256 = 0 then {t with x := (shareState t.x [(0x100cb0,14)]).val}
    else t
  else t

private theorem refresh_eq (pc remaining : Nat) (t : S) : refresh pc remaining t = t := by
  simp [refresh, words]

private def replay (step : S → Option S) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => (step s).bind fun t => replay step n (refresh s.pc n t)

private theorem replay_eq (step : S → Option S) (n : Nat) (s : S) :
    replay step n s = ServicePlatformHandlerRun.run step n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [replay, refresh_eq, ih, ServicePlatformHandlerRun.run]

def accept (lsr : Nat → Nat) (i : Bool) (m : BootByteWalk.Bytes) (x : Backend.X64.XSt)
    (fuel : Nat) : Option S := do
  let b := ranges m [(0x100223,0x1ea),(0x10050b,0x140),(0x101010,52)]
  let y := shareState x ((0x100cb0,14) :: following)
  let u ← replay (ServicePlatformSettleDispatchRun.step lsr b.val) fuel (start y.val)
  guard (u.pc = dest i)
  return u

theorem exact (lsr : Nat → Nat) (i : Bool) (m : BootByteWalk.Bytes) (x : Backend.X64.XSt)
    (fuel : Nat) : accept lsr i m x fuel = ServicePlatformPaidRun.accept lsr i m x fuel := by
  simp only [accept, bytes, words, replay_eq, ServicePlatformPaidRun.accept,
    ServicePlatformSettleDispatchRun.run]

#print axioms exact
end FormLang.Architecture.ServicePlatformReplayPaid
