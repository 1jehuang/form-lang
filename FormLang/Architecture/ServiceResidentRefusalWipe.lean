import FormLang.Architecture.ServiceResidentRefusalLive

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

/-- Every cut of the fixed resident scrub after the two edge and nine return steps. -/
theorem Recovery.wipe_at {origin x st d i r out v} (a : Recovery origin x st d i r out v)
    (ie : Bool) (irq : Mask.Supply) (k : Nat) (le : k ≤ 20523) :
    ∃ w, run origin ie st d irq (11+k) (.fault i r out ⟨0x11e77c,x⟩) = some (.post (.scrub v w)) ∧
      Scrub.Prefix resident (bytes (Enroll.machine v)) k w ∧ (k < 20523 → w.out = none) ∧
      (k ≤ 10256 → w.probes = []) ∧ (10256 ≤ k → w.stores = (writes resident).reverse) := by
  obtain ⟨w,ran,_,cut⟩ := (a.map.steps ie).cuts k le
  have p : Done.Flow st d irq 9 _ v := .cpu (.cpu a.body)
  refine ⟨w, link (link (back a.edge origin ie st d irq i r out)
    (post (Done.active_run p.run))) (post ?_), cut⟩
  simp only [Done.hand, a.saved.pc, ite_true, Done.scrub_run, ran, Option.map_some]

#print axioms Recovery.wipe_at
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
