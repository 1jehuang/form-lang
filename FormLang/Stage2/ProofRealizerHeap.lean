import FormLang.Stage2.ProofRealizer
import FormLang.Stage2.ProofRealizerFrame
import FormLang.Stage2.TermHeapFrame
import FormLang.Stage1.Run

/-!
Term jobs from the actual counted heap window, with no premise of kernel
verification, a correct table, an expected number of globals or a saved
verdict. `Accept` is the successful named-block trace with the arithmetic
and resource assumptions of `TermHeapFrame`, not instruction execution.
There is no completeness claim: abstract verification need not fit the
physical heap and shared budget. The source and staging correspondence
are independent checks, not claims that a driver implemented either one.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo SelfHost SelfHost.Stage1

private theorem pairs_at (m : Mem) (pc n : Nat) : At m pc (pairs m pc n) := by
  induction n generalizing pc with
  | zero => exact At_nil _ _
  | succ n ih => exact At_cons.mpr ⟨rfl,At_cons.mpr ⟨rfl,ih (pc+2)⟩⟩

theorem words_at (m : Mem) : At m 524288 (words m) := At_cons.mpr ⟨rfl,pairs_at m _ _⟩

theorem Verified.input {m u left table} (v : Verified m u left table) :
    At u.mem 524288 (words m) := by
  have cap : m 524288 ≤ (profile m).limit := (TermKernel.verifyWith_ok_iff.mp v.exactMode).1
  have bound := endPC_bound cap
  apply At_frame (words_at m)
  intro a lo hi
  rw [words,List.length_cons,pairs_length] at hi
  exact v.intact a lo (by unfold endPC at bound; omega)

end FormLang.Stage2.TermHeap

namespace FormLang.Stage2.ProofTerms
open TermMemo (Mem World)
open TermSource (Bytes)
open TermQuote (Snapshot)
open SelfHost (At)

variable {large : Bool} {s : Snapshot} {ds : Lines} {raw : Option Bytes} {w : Bytes}
  {m : Mem} {u : World} {left : Nat}

/-- The selector at base minus four is an action cap, not a text budget.
Every value other than exactly 524288 selects the small profile. -/
theorem profile_iff : TermHeap.profile m = mode large ↔ (m 524284 = 524288 ↔ large = true) := by
  cases large <;> by_cases h : m 524284 = 524288 <;> simp [TermHeap.profile,mode,h]

/-- A list merely sitting at base could be a prefix or include unrelated
trailing words. With the guarded header, `At` is exactly equality to the
slice consumed by the trace. Memory outside that slice is unconstrained. -/
theorem preflight_at_iff (ready : preflight large s ds (some w) = true) :
    At m 524288 w ↔ TermHeap.words m = w := by
  refine ⟨fun input => ?_,fun eq => eq ▸ TermHeap.words_at m⟩
  obtain ⟨f,_,parsed,rfl⟩ := preflight_some_iff.mp ready
  obtain ⟨n,wire,_,size⟩ := parsed.extent
  have header : m 524288 = n := (SelfHost.Stage1.At_cons.mp (wire ▸ input)).1
  apply List.ext_getElem
  · rw [TermHeap.words,List.length_cons,TermHeap.pairs_length,header,← size]
    exact (congrArg List.length wire).symm
  · intro i a b
    exact (TermHeap.words_at m i a).symm.trans (input i b)

/-- For the *same* physical trace recover both the verifier's actual table
and its final representation, including all memo and compaction effects. -/
theorem run_of_heap (ready : preflight large s ds (some w) = true)
    (sel : TermHeap.profile m = mode large) (input : At m 524288 w)
    (path : TermHeap.Accept m u left) :
    ∃ f table, Run large s ds (some w) f table ∧ TermHeap.Verified m u left table := by
  obtain ⟨f,h⟩ := preflight_some_iff.mp ready
  obtain ⟨table,v⟩ := path.sound
  refine ⟨f,table,⟨h.present,congrArg some h.frame.symm,h.source,?_⟩,v⟩
  rw [h.frame,← (preflight_at_iff ready).mp input,← sel]
  exact v.exactMode

/-- An observation alone need not be source-bound. Always combine it with
`preflight` on exactly the same optional frame, including the empty case. -/
def Observed (large : Bool) (w : Bytes) : Prop :=
  ∃ m u left, TermHeap.profile m = mode large ∧ At m 524288 w ∧ TermHeap.Accept m u left

/-- Drop-in soundness direction for the last conjunct of the Linux replay
contract. It neither assumes nor calls for evidence of `verifyWith`. -/
theorem check_of_heap (ready : preflight large s ds raw = true)
    (runs : ∀ w ∈ raw, Observed large w) : check large s ds raw = true := by
  refine check_split.mpr ⟨ready,?_⟩
  intro w hit
  obtain ⟨m,u,left,sel,input,path⟩ := runs w hit
  rw [Option.mem_def.mp hit] at ready
  obtain ⟨f,table,run,_⟩ := run_of_heap ready sel input path
  rw [Option.some.inj run.frame]
  exact ⟨table,run.verified⟩

end FormLang.Stage2.ProofTerms

namespace FormLang.Stage2.ProofGate
open ProofTerms TermKernel
open TermMemo (Mem World)
open SelfHost (At)
open ProofSource (Plan)
open TermQuote (Snapshot)

universe v
variable {large : Bool} {files : Files} {p : Plan} {s : Snapshot} {t : Transcript}
  {m : Mem} {u : World} {left : Nat} {w : ProofJobs.Cells}

/-- Only the term component is needed here. The frame remains intact,
the two finish words match the full list of source names, and the final
root pointers represent the very reducts of each source realizer. The
snapshot here is supplied. The full replay below also checks its source. -/
theorem From.term_heap (src : From large files p)
    (ready : preflight large s (lines p) (some w) = true)
    (sel : TermHeap.profile m = mode large) (input : At m 524288 w)
    (path : TermHeap.Accept m u left) :
    ∃ f table, OrderedRun large s p (some w) f table ∧ TermHeap.Verified m u left table ∧
      u.mem 524286 = (lines p).length ∧ u.mem 524287 = 1 ∧ At u.mem 524288 w ∧
      ∀ {i : Nat} {d}, (lines p)[i]? = some d → ∃ r entry target witness,
        Realizer large s p f table i d r entry target witness ∧
        TermHeap.Cells u (TermCompact.root (i+i)) ⟨entry.witness,entry.target⟩ ∧
        ∀ {D : Type v} (M : Model D), M.Satisfies ⟨r.kind,entry.level,target,witness⟩ := by
  obtain ⟨f,table,run,h⟩ := run_of_heap ready sel input path
  obtain ⟨_,ok⟩ := src
  have job := run.job ok
  refine ⟨f,table,job,h,h.count.trans job.count,h.flag,?_,?_⟩
  · rw [← (preflight_at_iff ready).mp input]; exact h.input
  intro i d pos
  obtain ⟨r,e,A,x,row⟩ := job.atIndex pos
  exact ⟨r,e,A,x,row,h.layout.globals row.slot,fun M => row.semantic M⟩

/-- Replace the term verdict in the full source gate by source-only guards
and the returning counted heap trace. In particular, a missing required
job cannot be justified by the absence of any failing trace. -/
theorem replay_of_heap (src : From large files p) (count : t.count = p.n)
    (wire : ProofJobs.decode large t.count t.bytes = some p.emit) (program : s.source = p.source.program)
    (spans : s.image.length ≤ 524288 ∧ s.source.length ≤ 131072 ∧ s.payload.length ≤ 241664)
    (affine : checkEquations s.image (equations p) t.affine = true)
    (logic : ProofLogic.check p.assigned t.logic = true)
    (ready : preflight large s (lines p) t.terms = true)
    (runs : ∀ w ∈ t.terms, Observed large w) : replay large files s t = true := by
  refine replay_iff.mpr ⟨p,src,count,?_,program,spans,affine,logic,check_of_heap ready runs⟩
  obtain ⟨_,ok⟩ := src
  rw [count] at wire
  exact ok.wire.mp wire

end FormLang.Stage2.ProofGate
