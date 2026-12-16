import FormLang.Architecture.ServiceResidentDoneDefs
import FormLang.Architecture.ServiceResidentMaskFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- The mask frame leaves the DONE text, banner bytes and count word intact. -/
theorem preserve {x y : XSt} {n : Nat} (t : Text x.m.mem) (a : Content x.m.mem n)
    (m : Mask.Keeps x y) : Text y.m.mem ∧ Content y.m.mem n := by
  have block (p len : Nat) (outside : p + len ≤ 0x11af58 ∨ 0x11afd0 ≤ p) :
      ServiceLoader.block (Prime.image y.m.mem) p len =
        ServiceLoader.block (Prime.image x.m.mem) p len := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [m _ (by unfold Mask.Away; omega)]
  exact ⟨⟨(block _ _ (by decide)).trans t.banner, (block _ _ (by decide)).trans t.loop,
    (block _ _ (by decide)).trans t.finish⟩,
    ⟨(block _ _ (by decide)).trans a.magic, (m _ (by unfold Mask.Away; decide)).trans a.number⟩⟩

#print axioms preserve
end FormLang.Architecture.ServiceResidentWitnessElf.Done
