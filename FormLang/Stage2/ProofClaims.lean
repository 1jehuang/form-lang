import FormLang.Stage2.NativeDecision
import FormLang.Stage2.ProofAffine
import FormLang.Stage2.ProofNamed
import FormLang.Stage2.ProofRealizerHeap

/-! Claims and execution of a recovered file. Logical interpretations
may have an empty index type. The term conclusion is relative to each
external algebra, not an assertion that a nontrivial algebra exists.
The same replay also gives the model-free normal-form exclusion in
`Realizer`. Affine application laws are word laws, separate from the
conditional natural-number semantics of ordinary scalar programs. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes)
open Backend.Rv64 Isa NativeBootstrap NativeTrapRun
open ProofSource ProofTerms ProofJobs
open TermQuote (Snapshot)

universe u
variable {files : Files} {p : Plan} {t : Transcript} {s : Snapshot} {large : Bool}
  {cs : List Nat} {ast : Stmt} {xs : List RInstr} {file : Bytes} {m : Nat → Nat}

/-- All declarations, including those imported before the root module.
No client chooses the list of mandatory jobs or a subset of the claims. -/
structure Claims (large : Bool) (files : Files) (p : Plan) (s : Snapshot) (t : Transcript) : Prop where
  source : From large files p
  checked : Passed large p s t
  wire : decode large t.count t.bytes = some p.emit
  count : t.count = p.source.decls.length
  names : (p.emit.jobs.flatMap Job.names).Perm (p.source.decls.map Decl.name)
  once : (p.emit.jobs.flatMap Job.names).Nodup
  logical : ∀ {ι : Type u} {d} {claim : Logic}, d ∈ p.source.decls → d.rule = .logic claim →
    ∃ gs j, ∃ w ∈ t.logic, ∃ prior,
      Job.mk 4 [d.name] (claim.payload gs) ∈ p.emit.jobs ∧
      ProofLogic.Linked prior ⟨d.name,claim,gs⟩ w j ∧
      ∀ (M : LogicCheck.Interpretation ι) (a : LogicLedger.Assignment),
        LogicLedger.denotes M a j.claim
  terms : ∀ {d}, d ∈ p.source.decls → d.rule = .term →
    ∃ i f table r entry target witness, OrderedRun large s p t.terms f table ∧
      Realizer large s p f table i d r entry target witness ∧
      ∀ {D : Type u} (M : TermKernel.Model D), M.Satisfies ⟨r.kind,entry.level,target,witness⟩
  equations : ∀ {d}, d ∈ p.source.decls → d.rule = .affine →
    AffineSource.accept d.line s.image = true ∧
      ∃ f, AffineSource.Source d.line s.image f ∧ f.words ∈ t.affine

theorem Passed.claims (ok : Passed large p s t) (src : From large files p) :
    Claims.{u} large files p s t := by
  obtain ⟨wire,count,names,once⟩ := ok.wire src
  exact ⟨src,ok,wire,count,names,once,fun mem rule => ok.logical src mem rule,
    fun mem rule => ok.realizer src mem rule,fun mem rule => ok.equation mem rule⟩

/-- Reconstruct named admission, including resource, label and scratch
checks. Neither successful translation nor an identified named program is
required from the caller. -/
theorem Selected.named_source (sel : Selected p cs) (lang : p.source.language = 2) :
    ∃ q, NamedControl.Admitted p.source.program q ∧ cs = NamedScalar.sysA q.code := by
  cases sel with
  | sys raw _ => cases raw.symm.trans lang
  | @named q code _ parsed lower fits =>
    have good : NamedControl.compile p.source.program = some code := by
      simp only [NamedControl.compile,NamedControl.parse_iff.mpr parsed,Option.bind_some,
        lower,Option.filter_eq_some_iff,decide_eq_true_eq]
      exact ⟨trivial,fits⟩
    obtain ⟨prog,h,rfl⟩ := NamedControl.compile_iff.mp good
    exact ⟨prog,h,rfl⟩

/-- The reloaded file on the right is a parameter, not a syntactically
rebuilt image. Application and Runnable retain the explicit entry,
arithmetic, memory, UART, inline-assembly and trap contracts. -/
structure ScalarImage (files : Files) (cs : List Nat) (t : Transcript) (file : Bytes)
    (m : Nat → Nat) (p : Plan) (ast : Stmt) (xs : List RInstr) : Prop where
  verified : Verified files t file p cs ast xs
  recorded : Recorded (compile ast) m
  commit : Commit m cs.length file
  measured : view p m = expected p ast xs
  quoted : TermQuote.fields (view p m) 2 = Artifact.codes (file.drop 0x5000)
  reloaded : payloadWords file = some (view p m).payload
  claims : Claims.{u} true files p (view p m) t
  affine : AffineClaims p ast xs t file
  application : Application ast file
  runnable : Runnable ast file
  named : p.source.language = 2 → ∃ q, NamedControl.Admitted p.source.program q ∧
    cs = NamedScalar.sysA q.code ∧ ast = .asm q.code ∧ NamedApplication q file

theorem Verified.image (v : Verified files t file p cs ast xs) (run : Compilation cs m) :
    ScalarImage.{u} files cs t file m p ast xs := by
  cases v.exact
  have build : Builds cs ast xs := ⟨v.parsed,v.fit,v.lower,v.size⟩
  obtain ⟨record,done⟩ := run.result build
  have same : view p m = expected p ast xs := emitted record done v.lower v.size
  have app := application_correct v.lower v.size
  have live : Runnable ast (compilerImage xs).data.toList := app.live (image_fits v.size)
  refine ⟨v,record,done,same,(payload (run.candidate build)).2.1,?_,?_,
    v.passed.affine_claims v.lower,app,live,?_⟩
  · rw [same,reload v.lower v.size]; rfl
  · rw [same]; exact v.passed.claims v.source
  · intro lang
    obtain ⟨q,src,text⟩ := v.input.named_source lang
    have parsed := v.parsed
    rw [text,NamedScalar.parse_sysA] at parsed
    cases Option.some.inj parsed
    exact ⟨q,src,text,rfl,named_correct src app live⟩

end FormLang.Stage2.ProofGate
