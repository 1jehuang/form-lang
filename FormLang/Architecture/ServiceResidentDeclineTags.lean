import FormLang.Architecture.ServiceResidentDeclineAbort

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

theorem Rejected.tags {ram x h st d s k u v} (a : Rejected ram x h st d s k u v) :
    ∃ ps lane xs, Fault h s.bp st d s.reads s.rx u.reads ps lane xs ∧ lane < 16 ∧
      Scrub.Low.byte u.base (base lane) = 0 ∧
      (∀ i, i < 16 → u.base.m.mem (0x600400+32*i) =
        (mark (Intake.ingest s.base (frames ps)) s.bp lane).m.mem (0x600400+32*i)) ∧
      (∀ p, p < base lane + 1 ∨ base lane + 1 + xs.length ≤ p →
        Scrub.Low.byte u.base p =
          Scrub.Low.byte (mark (Intake.ingest s.base (frames ps)) s.bp lane) p) := by
  obtain ⟨ps,lane,xs,bad,lt,sz,img,_,tag⟩ := a.partialRow
  refine ⟨ps,lane,xs,bad,lt,tag,?_⟩
  rw [img]
  have keep := untouched (s := s.base) (m := s.bp) (ps := ps) lt sz
  exact ⟨fun i hi => (keep.2 i hi).2, keep.1⟩

private theorem ingestFlag (x : XSt) (ps : List (Nat × Bytes)) (i : Nat)
    (fit : ∀ p ∈ ps, p.1 < 16 ∧ p.2.length ≤ 268) :
    (Intake.ingest x (frames ps)).m.mem (0x600400+32*i) = x.m.mem (0x600400+32*i) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨lt,sz⟩ := fit p (by simp)
    exact (ih (place x p.1 p.2) (fun q h => fit q (List.mem_cons_of_mem _ h))).trans
      ((ServiceResidentPacked.placed x _ _ lt sz).keep.frame _ (by omega))

private theorem markFlag (x : XSt) (m n i : Nat) :
    (mark x m n).m.mem (0x600400+32*i) =
      if i < n ∧ Enroll.testBit m i then 1 else x.m.mem (0x600400+32*i) := by
  induction n with
  | zero => simp [mark_zero]
  | succ n ih =>
    rw [mark_step]
    by_cases eq : i = n
    · subst i
      split <;> rename_i h
      · rw [ite_eq_left ⟨by omega,h⟩]
        exact ite_eq_left rfl
      · simp [ih,h]
    · have ne : 0x600400+32*i ≠ 0x600400+32*n := by omega
      simp only [show i < n+1 ↔ i < n by omega]
      split
      · exact (ite_eq_right ne).trans ih
      · exact ih

/-- Disabled lanes and lanes at or beyond the fault retain their entry flags. -/
theorem Rejected.flags {ram x h st d s k u v} (a : Rejected ram x h st d s k u v) :
    ∃ ps lane xs, Fault h s.bp st d s.reads s.rx u.reads ps lane xs ∧ lane < 16 ∧
      Scrub.Low.byte u.base (base lane) = 0 ∧
      ∀ i, i < 16 → u.base.m.mem (0x600400+32*i) =
        if i < lane ∧ Enroll.testBit s.bp i then 1 else s.base.m.mem (0x600400+32*i) := by
  obtain ⟨ps,lane,xs,bad,lt,tag,flags,_⟩ := a.tags
  refine ⟨ps,lane,xs,bad,lt,tag,?_⟩
  intro i hi
  rw [flags i hi, markFlag, ingestFlag]
  obtain ⟨bs,tail,ok⟩ := bad.order
  intro p hp
  have mem := List.mem_append_left ((lane,bs)::tail) hp
  have id : p.1 ∈ owners s.bp := by
    have ids : (ps ++ (lane,bs)::tail).map Prod.fst = owners s.bp := ok.ids
    rw [← ids]
    exact List.mem_map_of_mem mem
  exact ⟨List.mem_range.mp (List.mem_filter.mp id).1, ok.sizes p mem⟩

#print axioms Rejected.tags
#print axioms Rejected.flags

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
