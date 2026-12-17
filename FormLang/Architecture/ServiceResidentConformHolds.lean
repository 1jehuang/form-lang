import FormLang.Architecture.ServiceResidentConformInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)

theorem held {ram x h f st d irq p rows k m dst t z}
    (ready : Roundtrip.Ready ram x h p) (leg : Turn ram x h f st d irq p rows k m dst)
    (yes : dst = .exit true t z) : Admission.Holds p.bank (machine t) := by
  cases leg with
  | served _ _ last => cases last <;> cases yes
  | stop sent read ret =>
    injection yes with flag base
    subst t
    cases sent with
    | sent write =>
      have live := (ready.sent write).1.live.held
      cases read with
      | refused _ _ result =>
        have eq := result.result.symm.trans (of_decide_eq_true flag)
        exact absurd eq (by decide)
      | search _ _ pc => exact absurd (pc.symm.trans ret) (by decide)
      | stop pick _ _ mem =>
        apply live.transport
        intro a lo _
        exact (congrFun mem a).trans (pick.mask.path.keep a (by unfold Mask.Away; omega))
  | _ => cases yes

theorem retained {ram x h f st d irq p xs dst t z} {a : Bank}
    (s : Session ram x h f st d irq p xs dst) (agree : ∀ i, i < 16 → p.bank i = a i)
    (yes : dst = .exit true t z) :
    ∃ c : Bank, Sys.KResident.History p.count a (Roundtrip.records xs)
      (p.count + (Roundtrip.records xs).length) c ∧ Admission.Holds c (machine t) := by
  induction s generalizing a with
  | nil _ => cases yes
  | last ready turn _ =>
    have live := held ready turn yes
    have empty := (turn.success yes).1
    subst_vars
    refine ⟨a, .nil _ _, fun i hi => (live i hi).trans (agree i hi)⟩
  | @more p rows k m q xs dst _ turn _ ih =>
    obtain ⟨mid, head, next⟩ := turn.history agree
    obtain ⟨count, same⟩ := next q rfl
    obtain ⟨c, tail, live⟩ := ih same yes
    rw [count] at tail
    refine ⟨c, ?_, live⟩
    simpa only [Roundtrip.records, List.flatMap_cons, Leg.entries, List.length_append,
      List.length_map, Nat.add_assoc] using head.append tail

#print axioms held
#print axioms retained
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
