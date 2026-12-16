import FormLang.Architecture.ServiceResidentFabricSwitch
import FormLang.Architecture.ServiceResidentEnrollExecute

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

theorem kept {x y : XSt} {p n : Nat} (r : Scheduler.Table y p n)
    (z : ServicePilotRecurring.counter y = 0) (s : Prologue.Saved x y) (m : Bytes) :
    Scheduler.Table (backing m y) p n ∧ ServicePilotRecurring.counter (backing m y) = 0 ∧
    Prologue.Saved x (backing m y) := by
  refine ⟨r.transport ?_, (Nonce.Shared.fill_safe m y.m.mem 0x117018 (by decide)).trans z,
    s.transport ?_⟩
  · exact fun a page => Nonce.Shared.fill_safe m y.m.mem a (safe_read (.inl page))
  · intro a lo hi
    exact Nonce.Shared.fill_safe m y.m.mem a (safe_read (.inr (.inr (by omega))))

theorem rows {x : XSt} {b fs} (h : Admission.Holds b x) (g : Intake.Pending x fs) (m : Bytes) :
    Admission.Holds b (backing m x) ∧ Intake.Pending (backing m x) fs := by
  refine ⟨h.transport ?_, g.transport ?_⟩ <;> intro a lo hi <;>
    exact Nonce.Shared.fill_safe m x.m.mem a (safe_read (.inr (.inr (by omega))))

#print axioms kept
#print axioms rows

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
