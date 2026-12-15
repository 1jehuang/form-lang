import FormLang.Architecture.ServiceResidentRawChoice

/-! Meter projected receive effects only, allowing an indefinite initial idle. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

theorem meterMask (m : Nat) (status : ServicePilotWirePoll.Status) (i : Nat) :
    ResidentPoll.Idle status i (masked m) ∨
      ∃ j pass xs, ResidentPoll.Meter status i (masked m) 5165 j pass xs := by
  refine ResidentPoll.measure (a := UInt8.ofNat m)
    (tail := Traffic.receive (⟨m, []⟩ : Batch).bytes.tail) rfl (Traffic.receive_fixed _) ?_ status i
  change 1 ≤ 5165
  decide

theorem meterWide {h m ps lane len} (bad : Oversize h m ps lane len)
    (status : ServicePilotWirePoll.Status) (i : Nat) :
    ResidentPoll.Idle status i (wide m ps len) ∨
      ∃ j pass xs, ResidentPoll.Meter status i (wide m ps len) 5165 j pass xs := by
  refine ResidentPoll.measure (a := UInt8.ofNat m)
    (tail := Traffic.receive (⟨m, ps⟩ : Batch).bytes.tail ++ Traffic.receive (putLE 2 len))
    rfl ?_ ?_ status i
  · rw [Traffic.idles_append, Traffic.receive_fixed, Traffic.receive_fixed]
  · have bound := bad.bounds.2.2
    rw [body, List.length_append] at bound
    simp only [List.length_append, Traffic.receive, List.length_map, List.length_tail]
    omega

#print axioms meterMask
#print axioms meterWide

end FormLang.Architecture.ServiceResident.Raw
