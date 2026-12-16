import FormLang.Stage2.NamedMode
import FormLang.Stage2.ProofVector

/-! Independent ELF replay has two alternatives, not two choices for the
producer. The normalized source fixes the mode before any proof frames or
ELF bytes are examined. This is about the hosted checkers, not execution of
the host dispatcher or the guest assembler. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes)
open ProofSource (Plan)

variable {files : Files} {p q : Plan} {cs : List Nat} {v : NamedVector.Program}
  {t u : Transcript} {bs other : Bytes}

/-- Even a failed scalar compilation cannot be retried as a vector program
once its input has been selected from the same closure. -/
theorem Selected.disjoint_vector (input : Selected p cs) (src : From true files p)
    (vec : ProofVector.Source files q v) : False := by
  cases src.unique vec.source
  cases input with
  | sys lang _ => cases lang.symm.trans vec.named
  | named _ parsed _ _ => exact NamedMode.disjoint parsed vec.admitted.parsed

theorem verify_disjoint (scalar : verify files t bs = true)
    (vector : ProofVector.verify files u other = true) : False := by
  obtain ⟨_,_,_,_,s⟩ := verify_iff.mp scalar
  obtain ⟨_,_,v⟩ := ProofVector.source_of_verify vector
  exact s.input.disjoint_vector s.source v

/-- The artifact branch of independent replay. A proof-only library has no
candidate ELF and uses `replay` separately. -/
def verifyAny (files : Files) (t : Transcript) (bs : Artifact.Bytes) : Bool :=
  verify files t bs || ProofVector.verify files t bs

theorem verifyAny_iff : verifyAny files t bs = true ↔
    verify files t bs = true ∨ ProofVector.verify files t bs = true := Bool.or_eq_true_iff

/-- The negative half quantifies over *all* other transcripts and files,
not just another interpretation of the successful evidence. -/
theorem verifyAny_exclusive (pass : verifyAny files t bs = true) :
    (verify files t bs = true ∧ ∀ u other, ProofVector.verify files u other = false) ∨
    (ProofVector.verify files t bs = true ∧ ∀ u other, verify files u other = false) := by
  rcases verifyAny_iff.mp pass with scalar | vector
  · exact .inl ⟨scalar,fun _ _ => Bool.eq_false_iff.mpr (verify_disjoint scalar)⟩
  · exact .inr ⟨vector,fun _ _ => Bool.eq_false_iff.mpr (fun h => verify_disjoint h vector)⟩

theorem verifyAny_unique (a : verifyAny files t bs = true)
    (b : verifyAny files u other = true) : bs = other := by
  rcases verifyAny_iff.mp a with s | v <;> rcases verifyAny_iff.mp b with x | y
  · exact verify_unique s x
  · exact (verify_disjoint s y).elim
  · exact (verify_disjoint x v).elim
  · exact ProofVector.verify_unique v y

private theorem Verified.agreement {ast xs} (h : Verified files t bs p cs ast xs) :
    verify files u other = true ↔ Passed true p (expected p ast xs) u ∧ bs = other := by
  rw [verify_iff]
  constructor
  · rintro ⟨_,_,_,_,k⟩
    cases h.source.unique k.source
    cases h.input.unique k.input
    cases Option.some.inj (h.parsed.symm.trans k.parsed)
    cases Except.ok.inj (h.lower.symm.trans k.lower)
    exact ⟨k.passed,h.exact.symm.trans k.exact⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,_,_,_,{ h with passed := ok }⟩

/-- A single source plan and snapshot suffice to decide every future
attempt. They are recovered from the checks, not chosen by the producer. -/
theorem verifyAny_replay (pass : verifyAny files t bs = true) :
    ∃ p s, From true files p ∧ Passed true p s t ∧
      ∀ u other, verifyAny files u other = true ↔ Passed true p s u ∧ bs = other := by
  rcases verifyAny_exclusive pass with ⟨scalar,no⟩ | ⟨vector,no⟩
  · obtain ⟨_,_,_,_,h⟩ := verify_iff.mp scalar
    refine ⟨_,_,h.source,h.passed,?_⟩
    intro u other
    rw [verifyAny,no,Bool.or_false,h.agreement]
  · obtain ⟨_,_,_,_,_,_,_,run,h⟩ := ProofVector.verify_live vector 0 NativeTrapRun.reliable
    refine ⟨_,_,h.source.source,h.passed,?_⟩
    intro u other
    have eq := ((h.source.agreement run h.emission).mp vector).2
    rw [verifyAny,no,Bool.false_or,h.source.agreement run h.emission,eq]

/-- These checks are necessary, not sufficient. The logic checker allows
different witnesses for the same obligations, so we compare their count,
not e.g. the addresses chosen for internal nodes of a formula. -/
structure Transcript.Compatible (t u : Transcript) : Prop where
  bytes : t.bytes = u.bytes
  count : t.count = u.count
  affine : t.affine = u.affine
  logic : t.logic.length = u.logic.length
  terms : t.terms = u.terms

private theorem affine_unique {image lines ws vs}
    (a : checkEquations image lines ws = true) (b : checkEquations image lines vs = true) :
    ws = vs := by
  induction lines generalizing ws vs with
  | nil => cases ws <;> cases vs <;> first | rfl | contradiction
  | cons l ls ih =>
    cases ws <;> cases vs <;> try contradiction
    rw [checkEquations] at a b
    cases parse : AffineSource.parse l image with
    | none => rw [parse] at a; contradiction
    | some f =>
      simp only [parse,Bool.and_eq_true,beq_iff_eq] at a b
      exact congr (congrArg List.cons (a.1.1.symm.trans b.1.1)) (ih a.2 b.2)

private theorem logic_length {xs ws} (ok : ProofLogic.check xs ws = true) :
    ws.length = (xs.filterMap ProofLogic.project).length := by
  obtain ⟨_,linked,_⟩ := ProofLogic.check_sound (ι := Unit) ok
  rw [←linked.exact.2,List.length_map]
  simpa only [List.length_map] using congrArg List.length linked.exact.1

private theorem terms_unique {large snap ds a b}
    (x : ProofTerms.check large snap ds a = true) (y : ProofTerms.check large snap ds b = true) :
    a = b := by
  rcases ProofTerms.check_iff.mp x with ⟨empty,h⟩ | ⟨_,_,h⟩ <;>
    rcases ProofTerms.check_iff.mp y with ⟨absent,k⟩ | ⟨_,_,k⟩
  · exact h.trans k.symm
  · exact (k.present empty).elim
  · exact (h.present absent).elim
  · cases Option.some.inj ((TermSource.parse_iff.mpr h.source).symm.trans
      (TermSource.parse_iff.mpr k.source))
    exact h.frame.trans k.frame.symm

theorem Passed.compatible {s large} (a : Passed large p s t) (b : Passed large p s u) :
    t.Compatible u :=
  ⟨a.bytes.trans b.bytes.symm,a.count.trans b.count.symm,affine_unique a.affine b.affine,
    (logic_length a.logic).trans (logic_length b.logic).symm,terms_unique a.terms b.terms⟩

theorem verifyAny_compatible (a : verifyAny files t bs = true)
    (b : verifyAny files u other = true) : t.Compatible u := by
  obtain ⟨_,_,_,ok,exactly⟩ := verifyAny_replay a
  exact ok.compatible ((exactly u other).mp b).1

end FormLang.Stage2.ProofGate
