import FormLang.Architecture.ServiceResidentRepeatLeg

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)

/-- Every strict scan prefix retains the live memory guard before issue. -/
theorem Leg.scan_cut {ram origin h i count bank s u w b j y v f o}
    (a : Leg ram origin h i count bank s u w b j y v f o)
    (ie : Bool) (u' w' : Status) (irq : Mask.Supply) (k : Nat) (lt : k < o.scan) :
    ∃ q, drive origin ie u' w' irq k (enter v) = some (.scan (channels v) q) ∧
      Advance.Keeps (machine v) q.cpu ∧ Advance.Checked q := by
  have r := (native a.loaded a.pick).2
  have cut := Advance.first r.path (Or.inr rfl) k
  obtain ⟨q, path⟩ := Option.ne_none_iff_exists'.mp (cut.1.mpr (Nat.le_of_lt lt))
  refine ⟨q, ?_, r.before lt path⟩
  have same : route (channels v) q = .scan (channels v) q := by
    cases q with
    | gate z =>
      have ne : z.pc ≠ 0x11e5ad := fun pc => Nat.ne_of_lt lt (cut.2.1.mp ⟨_, path, Or.inr pc⟩)
      rw [route, ite_eq_right ne]
    | _ => rfl
  rw [enter, cache a.loaded.scan, ← same]
  exact Repeat.scan path origin ie u' w' irq (channels v)

#print axioms Leg.scan_cut
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
