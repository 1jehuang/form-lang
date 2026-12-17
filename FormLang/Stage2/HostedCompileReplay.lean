import FormLang.Stage2.HostedCompileVector
import FormLang.Stage2.ProofUnifiedMode

/-!
# Which independent verifier can accept the actual caller's file?

Source selection fixes the Sys text before any compiler, proof or file
result is considered. The agreement statements quantify over *all*
transcripts and proposed files. In particular a failed scalar build cannot
be reinterpreted as a successful vector build.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1
open ProofDriver (RAM read read_at read_eq write)

open RegisterGuest (Produced translation visible)
open NamedScalar (sysA)
open HostedProof (Guest Dispatch)

variable {seed : Artifact.Bytes} {s t : St} {xs cs ws : List Nat} {code : List Isa.Instr}
  {r d : Event} {g m : RAM} {es fs : List Event}

open ProofGate (From Files)

variable {files : Files} {p : ProofSource.Plan} {u : St}
open NativeBootstrap (Recorded Commit compilerImage Builds isaSnapshot)
open NativePublication (formOK elfOK narrowOK)
open Backend.Rv64 (RInstr)

variable {ast : Isa.Stmt} {rv : List RInstr}
open FormLang.Simd.Relocation FormLang.Simd.Relocation.VectorPlan
open Artifact (Bytes)
open ProofGate
open HostPort (Fits)
open SimdGuest.Host.Witness (window)

variable {q : NamedVector.Program} {rs : List (List Nat)} {input image body file : Bytes}
  {e : Event} {snap : TermQuote.Snapshot}

variable {tr : Transcript} {other : Bytes}

inductive Route (files : Files) (p : ProofSource.Plan) : List Nat → List Nat → Prop where
  | scalar {cs : List Nat} (src : From true files p) (sel : Selected p cs) : Route files p [] cs
  | vector {q : NamedVector.Program} (src : ProofVector.Source files p q) : Route files p q.records q.text

theorem route (src : From true files p) (ok : supply p = some (ws,cs)) : Route files p ws cs := by
  unfold supply at ok
  split at ok
  · cases ok
  rename_i nonempty
  split at ok
  · rename_i raw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact .scalar src (.sys raw nonempty)
  rename_i named
  have lang := (Jobs.bounds src).language.resolve_left named
  obtain ⟨_,made,rfl⟩ := RegisterGuest.translation_iff.mp ok
  rcases made with ⟨_,a,rfl,rfl⟩ | ⟨_,a,rfl,rfl⟩
  · exact .scalar src (.named lang a.1 a.lowered a.2.output)
  exact .vector ⟨src,lang,a⟩

theorem scalar_supplied (h : Selected p cs) : supply p = some ([],cs) := by
  have sel := select_iff.mpr h
  cases h with
  | sys lang more => rw [supply,ite_eq_right more,ite_eq_left lang]
  | named lang parsed _ _ =>
    have more : p.source.program ≠ [] := List.length_pos_iff.mp parsed.1.1
    simp only [select,lang,show (2:Nat) ≠ 1 by decide,↓reduceIte] at sel
    simp only [supply,more,lang,show (2:Nat) ≠ 1 by decide,↓reduceIte,translation,sel]

theorem vector_supplied (a : ProofVector.Source files p q) : supply p = some (q.records,q.text) := by
  have more : p.source.program ≠ [] := List.length_pos_iff.mp a.admitted.parsed.1.1
  rw [supply,ite_eq_right more,ite_eq_right (by rw [a.named]; decide)]
  exact RegisterGuest.translation_iff.mpr ⟨_,.inr ⟨_,a.admitted,rfl,rfl⟩,rfl⟩

def Denied (files : Files) := ∀ tr other, verifyAny files tr other ≠ true

theorem denied_input (src : From true files p) (bad : supply p = none) : Denied files := by
  intro tr file yes
  rcases verifyAny_iff.mp yes with scalar | vector
  · obtain ⟨_,_,_,_,run⟩ := verify_iff.mp scalar
    cases src.unique run.source
    rw [scalar_supplied run.input] at bad; cases bad
  obtain ⟨_,_,run⟩ := ProofVector.source_of_verify vector
  cases src.unique run.source
  rw [vector_supplied run] at bad; cases bad

theorem denied_scalar (src : From true files p) (sel : Selected p cs)
    (bad : ¬ NativeBootstrap.Compiles cs) : Denied files := by
  intro tr file yes
  rcases verifyAny_iff.mp yes with scalar | vector
  · obtain ⟨_,_,_,_,run⟩ := verify_iff.mp scalar
    cases src.unique run.source
    cases sel.unique run.input
    exact bad ⟨_,run.parsed,run.fit,_,run.lower,run.size⟩
  obtain ⟨_,_,run⟩ := ProofVector.source_of_verify vector
  exact sel.disjoint_vector src run

def Agrees (files : Files) (p : ProofSource.Plan) (snap : TermQuote.Snapshot) (file : Bytes) : Prop :=
  ∀ tr other, verifyAny files tr other = true ↔ Passed true p snap tr ∧ file = other

theorem Agrees.scalar (src : From true files p) (sel : Selected p cs) (build : Builds cs ast rv) :
    Agrees files p (expected p ast rv) (compilerImage rv).data.toList := by
  intro tr other
  rw [verifyAny_iff,verify_iff]
  constructor
  · rintro (⟨_,_,_,_,run⟩|vec)
    · cases src.unique run.source
      cases sel.unique run.input
      cases Option.some.inj (build.parsed.symm.trans run.parsed)
      cases Except.ok.inj (build.lower.symm.trans run.lower)
      exact ⟨run.passed,run.exact⟩
    obtain ⟨_,_,run⟩ := ProofVector.source_of_verify vec
    exact (sel.disjoint_vector src run).elim
  rintro ⟨pass,same⟩
  exact .inl ⟨_,_,_,_,src,sel,build.fit,build.parsed,build.lower,build.size,pass,same⟩

theorem Agrees.vector (src : ProofVector.Source files p q) (lower : Backend.Rv64.lowerA (reserve q.image) = .ok rv)
    (hit : compact q.image = some rs) (eq : ProofVector.raw g = rv.map RInstr.encode) :
    Agrees files p (ProofVector.snapshot p rs (patched q.image (ProofVector.raw g)))
      (ProofVector.candidate rv (patched q.image (ProofVector.raw g))) := by
  intro tr other
  have no : verify files tr other ≠ true := by
    intro ok
    obtain ⟨_,_,_,_,run⟩ := verify_iff.mp ok
    exact run.input.disjoint_vector run.source src
  have parsed := NamedVector.compile_iff.mpr ⟨q,src.admitted,rfl⟩
  rw [verifyAny_iff,or_iff_right no]
  simp only [ProofVector.verify,plan_iff.mpr src.source,Option.any_some,src.named,beq_self_eq_true,
    Bool.true_and,parsed,lower,Except.toOption,hit,← eq,check_iff,Bool.and_eq_true,beq_iff_eq]

end FormLang.Stage2.HostedCompile
