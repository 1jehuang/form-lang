import FormLang.Architecture.ServicePilotTickFailTail
import FormLang.Architecture.ServicePilotPrefixTimer

namespace FormLang.Architecture.ServicePilotTickExpire

open Backend.X64 BootInterrupt ServicePilotPrefixTimer
open BootPair (token)
open ServicePilotWitnessElf (pilot)
open ServicePilotRetirement (pilot_checks)
open ServicePilotDeliveredAD (OffTables primeAD_off)

structure Refused (mem : BootByteWalk.Bytes) (u : Sys.X86Trap.St) (y : XSt) (pc : Nat)
    (gf : Nat → Nat) (irr : Nat → Bool) (z : XSt) : Prop where
  delivered : Delivered y (view mem u y pc) gf irr
  handler : ServicePilotHandler.handle pilot (entry y (view mem u y pc) gf) =
    some ⟨.retire, true, 0⟩
  expired : ServicePilotExitBridge.Expired pilot (entry y (view mem u y pc) gf) z
  /-- Tail projection assumes control, RAM and completing port operations,
  not continuous machine stepping. -/
  fail : ∀ s j, ServicePilotTickFailTail.Failed z s j (ServicePilotTickFailTail.run z s j)

theorem expire {mem u y pc k} (p : Prefix mem u y pc k 1) (gf : Nat → Nat)
    (irr : Nat → Bool) (raised : irr 0 = true) : ∃ z, Refused mem u y pc gf irr z := by
  have d := p.deliver gf irr raised
  have handler := d.handle
  rw [p.budget] at handler
  let x := entry y (view mem u y pc) gf
  have off : OffTables (token false + 40) ∧ OffTables 0x117000 := by
    constructor <;> intro t <;> cases t <;>
      simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token]
  have one : x.m.mem (token false + 40) = 1 := by
    simp [x, entry, install, current, ServicePilotDenied.frame_val, token]
    exact (primeAD_off p.ready false off.1).trans p.budget
  have wanted : x.m.mem 0x117000 = 129 := by
    simp [x, entry, install, current, ServicePilotDenied.frame_val]
    exact (primeAD_off p.ready false off.2).trans p.expected
  obtain ⟨z, h⟩ := ServicePilotExitBridge.expired pilot_checks.handler pilot_checks.term
    d.saved rfl one wanted handler
  exact ⟨z, d, handler, h, ServicePilotTickFailTail.fail z⟩

#print axioms expire
end FormLang.Architecture.ServicePilotTickExpire
