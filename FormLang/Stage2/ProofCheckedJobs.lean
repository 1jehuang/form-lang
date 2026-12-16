import FormLang.Stage2.ProofDriver
import FormLang.Stage2.ProofClaims

/-! Recover all mandatory jobs from one actual driver walk, with a
single concrete ordered heap table for the term declarations. The guest
call and parser correspondence cuts are exactly those of ProofDriver.
The profile is the unsealed artifact branch. No parser/checker frame,
initial zero scratch, job count, or transcript is supplied by the client. -/
namespace FormLang.Stage2.ProofGate
open ProofSource ProofJobs ProofTerms ProofDriver
open TermQuote (Snapshot)
open Artifact (Bytes)

universe u
variable {files : Files} {p : Plan} {s : Snapshot} {seed : Bytes} {dirty h : RAM} {io : Ports}

/-- Slot 21 caller layout. Profile and module counts come from the host,
not from user-supplied evidence or a checker return. -/
structure Prepared (p : Plan) (s : Snapshot) (dirty h : RAM) : Prop where
  setup : prepare dirty 524288 p.n p.emit.bytes s.image s.payload = some h
  input : Input h p.emit
  profile : h 12012 = 524288
  count : h 12004 = p.n
  same : snapshot h = s

theorem From.prepare (src : From true files p) (program : s.source = p.source.program)
    (image : s.image.length ≤ 524288) (payload : s.payload.length ≤ 241664) (dirty : RAM) :
    ∃ h, Prepared p s dirty h := by
  obtain ⟨_,plan⟩ := src
  have decoded : decode (large 524288) p.n p.emit.bytes = some p.emit := plan.wire.mpr rfl
  obtain ⟨h,setup,input,sel,count,same⟩ := prepare_decode dirty decoded image payload
  refine ⟨h,setup,input,sel,count,same.trans ?_⟩
  cases s
  simp only [Plan.emit] at *
  cases program; rfl

theorem Prepared.big (a : Prepared p s dirty h) : large (h 12012) = true := by
  rw [a.profile]; rfl

/-- Only the actual traversal defines these bytes, including repeated
frames at different positions. An empty group has no fabricated kernel call. -/
def evidence (p : Plan) (h : RAM) (io : Ports) := transcript h io p.emit.language

def termJob (p : Plan) : Job :=
  ⟨3,(lines p).map Decl.name,text (lines p)⟩

def CheckedHeap (p : Plan) (s : Snapshot) (h : RAM) (io : Ports) : Prop :=
  let j := termJob p
  (lines p = [] ∧ frames h io 3 = []) ∨
    (lines p ≠ [] ∧ frames h io 3 = [frame h io j] ∧ Called h io j ∧
      ∃ m u left f table,
        TermHeap.profile m = mode true ∧ SelfHost.At m 524288 (frame h io j) ∧
        TermHeap.Accept m u left ∧ Same (checked h io j) u.mem ∧
        OrderedRun true s p (some (frame h io j)) f table ∧ TermHeap.Verified m u left table ∧
        u.mem 524286 = (lines p).length ∧ u.mem 524287 = 1 ∧ SelfHost.At u.mem 524288 (frame h io j) ∧
        ∀ {i : Nat} {d}, (lines p)[i]? = some d → ∃ r entry target witness,
          Realizer true s p f table i d r entry target witness ∧
          TermHeap.Cells u (TermCompact.root (i+i)) ⟨entry.witness,entry.target⟩ ∧
          ∀ {D : Type u} (M : TermKernel.Model D), M.Satisfies ⟨r.kind,entry.level,target,witness⟩)

theorem Prepared.heap (a : Prepared p s dirty h) (src : From true files p)
    (calls : Returned seed h io) (ok : verdict h io = 1) (binding : Corresponds h io p) :
    CheckedHeap.{u} p s h io := by
  have order := (projections src a.input ok).2.2
  by_cases empty : lines p = []
  · exact .inl ⟨empty,by simpa only [empty,List.isEmpty_nil,ite_true] using order⟩
  have one : frames h io 3 = [frame h io (termJob p)] := by
    rw [order,ite_eq_right (fun hit => empty (List.isEmpty_iff.mp hit))]; rfl
  have hit : termJob p ∈ (run h io).seen := by
    have js : termJob p ∈ p.emit.jobs := by
      have groupEq := (projection src).2.2
      refine ((selected (kind := 3) (j := termJob p) (js := p.emit.jobs)).mp ?_).1
      rw [groupEq,group,ite_eq_right (fun q => empty (List.isEmpty_iff.mp q))]
      exact List.mem_singleton.mpr rfl
    rcases a.input.outcome io with ⟨full,_⟩ | ⟨_,_,_,_,_,_,_,bad⟩
    · rw [full]; exact js
    · have none := verdict_iff.mp ok
      rw [bad] at none; contradiction
  obtain ⟨m,u,left,sel,here,path,same,_⟩ := calls.heap ok hit rfl
  rw [a.big] at sel
  have ready := binding.terms
  rw [a.big,a.same,one,List.head?_cons] at ready
  obtain ⟨f,table,job,v⟩ := src.term_heap.{u} ready sel here path
  have pre := (attempt_iff.mp ((consumed (verdict_iff.mp ok)).2.accepted _ hit)).1
  exact .inr ⟨empty,one,⟨hit,pre⟩,m,u,left,f,table,sel,here,path,same,job,v⟩

/-- A successful *checked* driver verdict carries the interpretation of
all declarations on the supplied snapshot, and a representation proof for
every physical term root. No existential proof trace unrelated to this
frame can stand in for one of the driver calls. -/
theorem Prepared.sound (a : Prepared p s dirty h) (verified : LinuxSeed.verify seed = true)
    (src : From true files p) (calls : Returned seed h io) (yes : authorize h io p = true) :
    Claims.{u} true files p s (evidence p h io) ∧ CheckedHeap.{u} p s h io ∧
    (run h io).seen = p.emit.jobs ∧ ∀ j ∈ p.emit.jobs, Called h io j := by
  rw [authorize,Bool.and_eq_true,beq_iff_eq,corresponds_iff] at yes
  obtain ⟨ok,binding⟩ := yes
  have pass := passed verified a.big src a.input calls binding ok
  rw [a.same] at pass
  rcases dispatch verified a.big src a.input calls with ⟨bad,_⟩ | ⟨_,full,_,_,every,_⟩
  · cases bad.symm.trans ok
  exact ⟨pass.claims src,a.heap src calls ok binding,congrArg (·.seen) full,every⟩

end FormLang.Stage2.ProofGate
