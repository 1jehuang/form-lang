import FormLang.Architecture.ServiceResidentMaskFrame
import FormLang.Architecture.ServiceResidentMaskToken
import FormLang.Architecture.ServiceResidentMaskAttach

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- At the READY echo endpoint, the fabric supplies the code and idle token. -/
theorem held {ram cpu plan x ie st d q s rs h} (boot : Startup.Run ram cpu plan x)
    (r : Enroll.Fabric.execute x ie st d q = some (.header s,rs))
    (a : Enroll.Installed ram x h s) : Held x s.toCore :=
  ⟨a.ready.sp, a.ports.1, a.ports.2.1, a.ports.2.2.1, attached boot r, inactive boot r,
    a.saved.transport (fun _ _ _ => rfl)⟩

theorem Text.keep {x y : XSt} (t : Text x.m.mem) (k : Keeps x y) : Text y.m.mem := by
  have block (a n : Nat) (lo : 0x11e428 ≤ a) :
      ServiceLoader.block (Prime.image y.m.mem) a n =
        ServiceLoader.block (Prime.image x.m.mem) a n := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [k _ (by unfold Away; omega)]
  exact ⟨(block _ _ (by decide)).trans t.poll, (block _ _ (by decide)).trans t.exit,
    (block _ _ (by decide)).trans t.read, (block _ _ (by decide)).trans t.guard⟩

#print axioms held
#print axioms Text.keep
end FormLang.Architecture.ServiceResidentWitnessElf.Mask
