import FormLang.Stage2.ProofVectorOverlay
import FormLang.Stage2.ProofHosted

/-! Independent replay for the named vector path. Starting from the file
closure, compute the reservations, compact ISA, ordinary lowering, patched
ELF, and proof snapshots. No supplied plan, ISA, layout, raw words, patch
or success flag. These algorithms are not execution proofs of registers,
compile, simd or proofs.form. See ProofVectorFrame for the scalar run. -/
namespace FormLang.Stage2.ProofVector
open Backend.Rv64 NativeBootstrap NativeTrapRun Simd.Relocation Simd.Relocation.VectorPlan
open ProofGate (Files From Transcript Passed)
open NamedVector (Program Admitted)
open Artifact (Bytes)

variable {files : Files} {q : ProofSource.Plan} {p : Program} {t : Transcript} {file : Bytes}
  {m : Nat → Nat} {hw : World} {counter : Nat} {rows : List (List Nat)} {input image body : Bytes}

/-- The proof input is the post-compaction ISA, pre-assembly normalized
program and post-patch payload without the five prefix pages. -/
def snapshot (q : ProofSource.Plan) (rows : List (List Nat)) (code : List Nat) : TermQuote.Snapshot :=
  ⟨rows.flatten,q.source.program,code⟩

def candidate (xs : List RInstr) (code : List Nat) :=
  (compilerImage xs).data.toList.take 0x5000 ++ words32 code

def verify (files : Files) (t : Transcript) (file : Bytes) : Bool :=
  (ProofGate.plan true files).any fun q =>
    q.source.language == 2 &&
      (NamedVector.compile q.source.program).any fun rs =>
      (lowerA (reserve rs)).toOption.any fun xs =>
      (compact rs).any fun rows =>
        let code := patched rs (xs.map RInstr.encode)
        ProofGate.check true q (snapshot q rows code) t && candidate xs code == file

structure Source (files : Files) (q : ProofSource.Plan) (p : Program) : Prop where
  source : From true files q
  named : q.source.language = 2
  admitted : Admitted q.source.program p

private theorem any {α : Type} (a : Option α) (f : α → Bool) :
    a.any f = true ↔ ∃ x, a = some x ∧ f x = true := by cases a <;> simp

/-- All prerequisites for deriving a real run are recovered without any
assertion that a proof job or a compiler has passed. -/
theorem source_of_verify (pass : verify files t file = true) : ∃ q p, Source files q p := by
  simp only [verify,any,Bool.and_eq_true,beq_iff_eq] at pass
  obtain ⟨plan,src,lang,_,code,_⟩ := pass
  obtain ⟨prg,h,_⟩ := NamedVector.compile_iff.mp code
  exact ⟨_,_,ProofGate.plan_iff.mp src,lang,h⟩

theorem Source.unique {q' p'} (h : Source files q p) (k : Source files q' p') :
    q = q' ∧ p = p' := by
  cases h.source.unique k.source
  exact ⟨rfl,Option.some.inj ((NamedVector.parse_iff.mpr h.admitted.parsed).symm.trans
    (NamedVector.parse_iff.mpr k.admitted.parsed))⟩

/-- A comparison of the independent verifier with the bytes of the
*actual* RAM overlay. No particular transcript or file is assumed valid. -/
theorem Source.agreement (src : Source files q p) (s : Scalar hw counter p m)
    (emit : Emission p.image (raw m) rows input image body) :
    verify files t file = true ↔
      Passed true q (snapshot q rows (patched p.image (raw m))) t ∧
      (output m).take 0x5000 ++ body = file := by
  obtain ⟨xs,lower,fits,commit⟩ := s.committed
  have words : raw m = xs.map RInstr.encode := ProofGate.emitted_payload commit lower fits
  have bodyEq := emit.payload
  rw [HostPacking.pack32_exact,Artifact.packElf_exact] at bodyEq
  have parsed := NamedVector.compile_iff.mpr ⟨p,src.admitted,rfl⟩
  simp only [verify,ProofGate.plan_iff.mpr src.source,Option.any_some,src.named,beq_self_eq_true,
    Bool.true_and,parsed,lower,Except.toOption,emit.compacted,←words,ProofGate.check_iff,
    Bool.and_eq_true,beq_iff_eq,candidate,commit.valid.2.2.2,bodyEq.2]

/-- The compacted first row must be VINIT. Even if every other field
matches, no scalar affine frame can be a proof about this image. -/
theorem no_equation {rs code} (valid : Valid rs) (done : compact rs = some rows)
    (pass : Passed true q (snapshot q rows code) t) {d : ProofSource.Decl}
    (mem : d ∈ q.source.decls) : d.rule ≠ .affine := by
  intro eq
  obtain ⟨_,f,cert,_⟩ := pass.equation mem eq
  obtain ⟨n,tail,rfl,_⟩ := valid
  obtain ⟨field,first,hit⟩ := compact_at done (i := 0) (by rfl)
  have impossible := congrArg List.head? cert.image_eq
  cases rows with
  | nil => contradiction
  | cons r rest =>
    cases Option.some.inj first
    cases Option.some.inj hit
    have tag : some 16 = (Isa.assemble (f.code.map AffineCheck.Op.instr)).head? := impossible
    generalize f.code = ops at tag
    cases ops with
    | nil => contradiction
    | cons i more => cases i <;> cases tag

/-- Reconstruct the checks guarding stage dispatch, compact-image copying
and the patch length. No call on the proof transcript until they pass. -/
def forward (ws : List Nat) (n : Nat) (m : Nat → Nat) : Option Output := do
  if ¬(0 < ws.length ∧ ws.length ≤ 65536 ∧ NativePublication.formOK m n ∧
      NativePublication.elfOK m ∧ 0 < (isaSnapshot m).length ∧
      (isaSnapshot m).length ≤ 65536) then none else
  let (rs,code) ← runWords (packet ws m)
  if 0 < rs.flatten.length ∧ rs.flatten.length ≤ (isaSnapshot m).length ∧
      rs.flatten.length + code.length = rs.flatten.length + (m 5242879 - 5248000) then
    some (rs,code)
  else none

theorem Staged.forward_eq {ws n rs code} (h : Staged ws m n input rs code) :
    forward ws n m = some (rs,code) := by
  obtain ⟨pos,le,status⟩ := h.passed
  rw [h.result,VectorPlan.status] at status
  have size := congrArg (fun x => x.2.2) status
  have ok := And.intro h.plan.1 (And.intro h.plan.2 (And.intro h.guard.1 (And.intro h.guard.2 h.width)))
  rw [forward,ite_eq_right (fun no => no ok),h.result,Option.bind_eq_bind,Option.bind_some]
  exact ite_eq_left ⟨pos,le,by rw [← h.limit]; exact size⟩

open HostFile (Directory Request)

/-- Publication uses the original two-stream named handoff. In particular
neither compact rows nor patched words are received from the proof client. -/
def publish (files : Files) (m : Nat → Nat) (t : Transcript) (d : Directory) (r : Request) :=
  let dispatch := do
    let plan ← ProofGate.plan true files
    if plan.source.language ≠ 2 then none else
    let (ws,text) ← NamedVector.translate plan.source.program
    let (rs,code) ← forward ws text.length m
    let cells := overlay m code
    if ProofGate.check true plan (snapshot plan rs (raw cells)) t then some (cells,text.length)
    else none
  match dispatch with
  | none => (false,d)
  | some (cells,n) => HostFile.install d r cells n

/-- The same live run determines the publication outcome for all proof
attempts and directories. Failure before staging leaves *all* names alone. -/
structure Result (files : Files) (m : Nat → Nat) (file : Bytes) : Prop where
  exact : ∀ t d r, publish files m t d r =
    if verify files t file then ProofGate.stage d r file else (false,d)
  unique : ∀ t bs, verify files t bs = true → bs = file

variable {d : Directory} {r : Request}

theorem Source.result (src : Source files q p) (s : Scalar hw counter p m)
    (emit : Emission p.image (raw m) rows input image body)
    (stage : Staged p.records m p.text.length input rows (patched p.image (raw m))) :
    Result files m ((output m).take 0x5000 ++ body) := by
  constructor
  · intro tr dir req
    have valid := src.agreement (t := tr) (file := (output m).take 0x5000 ++ body) s emit
    rw [and_iff_left rfl,←ProofGate.check_iff] at valid
    simp only [publish,ProofGate.plan_iff.mpr src.source,Option.bind_eq_bind,Option.bind_some,
      src.named,ne_eq,not_true_eq_false,↓reduceIte,src.admitted.published,
      stage.forward_eq,changed emit.scalar.size.2,valid]
    by_cases pass : ProofGate.check true q (snapshot q rows (patched p.image (raw m))) tr = true
    · simp only [pass,↓reduceIte,HostFile.install,(s.reloaded emit).candidate,ProofGate.stage]
    · rw [ite_eq_right pass,ite_eq_right pass]
  · intro tr bs ok
    exact ((src.agreement s emit).mp ok).2.symm

theorem Result.success (h : Result files m file) :
    (publish files m t d r).1 = true ↔ verify files t file = true ∧ HostFile.Accepted d r file := by
  rw [h.exact]; split <;> simp_all only [ProofGate.stage_iff,true_and,false_and,reduceCtorEq]

theorem Result.entry (h : Result files m file) :
    (publish files m t d r).2 r.name =
      if (publish files m t d r).1 then some file else d r.name := by
  rw [h.exact]; split
  · exact ProofGate.stage_entry
  · rfl

end FormLang.Stage2.ProofVector
