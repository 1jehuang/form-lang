import FormLang.Architecture.ServiceResidentNotifyFinish
import FormLang.Architecture.ServiceResidentNotifyAgain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

/-- After nine return steps the scrub prefix is independent of input and IRQ supplies. -/
theorem Recovery.wipe_at {origin st d s v} (a : Recovery origin st d s v) (ie : Bool)
    (k : Nat) (le : k ≤ 20523) :
    ∃ w, Scrub.Prefix resident (bytes (machine v)) k w ∧ (k < 20523 → w.out = none) ∧
      (k ≤ 10256 → w.probes = []) ∧ (10256 ≤ k → w.stores = (writes resident).reverse) ∧
      ∀ (u data : Status) (irq : Mask.Supply), drive origin ie u data irq (9+k) (target ie s) =
        some (post (.scrub v w)) := by
  obtain ⟨w,ran,_,pre,out,probes,stores⟩ := (a.map.steps ie).cuts k le
  refine ⟨w,pre,out,probes,stores,?_⟩
  intro u data irq
  rw [target, ite_eq_left a.pc]
  have p : Done.Flow u data irq 9 s v := .cpu (.cpu (a.again u data).body)
  refine append (drive_post (Done.active_run p.run)) (drive_post ?_)
  simp only [Done.hand, a.saved.pc, ite_true, Done.scrub_run, ran, Option.map_some]

#print axioms Recovery.wipe_at
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
