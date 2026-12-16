import FormLang.Stage2.ProofRealizerHeap
import FormLang.Stage2.TermHeapExamples

/-! Controls for the source binding, not just the verifier. A concrete
successful dirty-RAM trace discharges the term job under both profiles.
The larger repeated-quotation case is an executable regression only. -/
namespace FormLang.Stage2.ProofTerms.Tests
open ProofSource (ascii Plan Decl)
open TermMemo (Mem)
open TermHeap.Regression (image accepts)

private def u : Decl := ⟨[85],ascii "def U:Type:=Prop",.term⟩
private def files : ProofGate.Files := [([82],ascii "import A\nF"),([65],u.line)]
private def demo : Plan := ⟨⟨[[70]],[u],[]⟩,[⟨u,[]⟩]⟩
private def snap : TermQuote.Snapshot := ⟨[],[70],[]⟩
private def frame (op : Nat) := [3,0,1,0,0,op,0]
private def transcript : ProofGate.Transcript := ⟨demo.emit.bytes,1,[],[],some (frame 7)⟩

private theorem planned (large : Bool) : ProofGate.From large files demo := by
  apply ProofGate.plan_iff.mp
  cases large <;> decide +kernel

private theorem ready (large : Bool) :
    preflight large snap (lines demo) (some (frame 7)) = true := by
  cases large <;> decide +kernel

private def selected (large : Bool) (m : Mem) := Isa.upd m 524284 (if large then 524288 else 0)

/-- A `def` from the sibling, not the root. The profile selector and the
counted pairs are staged, but all other entry words can be arbitrary. -/
private theorem replayed (large : Bool) (dirty : Mem) :
    ProofGate.replay large files snap transcript = true ∧
    ∃ out left f table r e A x,
      TermHeap.Accept (image (selected large dirty) 7) out left ∧
      Realizer large snap demo f table 0 u r e A x ∧
      TermHeap.Cells out 10000 ⟨e.witness,e.target⟩ ∧
      ∀ {D : Type} (M : TermKernel.Model D), M.Satisfies ⟨r.kind,e.level,A,x⟩ := by
  let m := image (selected large dirty) 7
  have sel : TermHeap.profile m = mode large := by cases large <;> rfl
  have input : SelfHost.At m 524288 (frame 7) := TermHeap.words_at m
  have path := accepts (selected large dirty)
  have runs : ∀ w ∈ transcript.terms, Observed large w := by
    intro w hit
    cases Option.some.inj hit
    exact ⟨m,_,_,sel,input,path⟩
  have src := planned large
  obtain ⟨f,table,_,_,_,_,_,rows⟩ := src.term_heap (ready large) sel input path
  obtain ⟨r,e,A,x,row,root,sat⟩ := rows (i := 0) (d := u) rfl
  refine ⟨?_,_,_,f,table,r,e,A,x,path,row,root,sat⟩
  obtain ⟨_,ok⟩ := src
  exact ProofGate.replay_of_heap (planned large) rfl (ok.wire.mpr rfl) rfl (by decide)
    rfl rfl (ready large) runs

private def bad : Decl := ⟨[85],ascii "theorem U:Type by term Prop",.term⟩

/-- Changing only the commit kind is correctly framed but not provable.
There is no alternative accepting staging on *any* dirty memory. -/
private theorem reject_theorem (large : Bool) :
    preflight large snap [bad] (some (frame 8)) = true ∧ ¬Observed large (frame 8) := by
  have ok : preflight large snap [bad] (some (frame 8)) = true := by cases large <;> decide +kernel
  refine ⟨ok,fun observed => ?_⟩
  have yes := check_of_heap ok (fun w hit => Option.some.inj hit ▸ observed)
  obtain ⟨_,accepted⟩ := (check_split.mp yes).2 _ rfl
  have fail : TermKernel.verifyWith (mode large) (frame 8) = .error 1 := by cases large <;> rfl
  rw [fail] at accepted
  contradiction

-- A valid but unrelated trace, missing or extra jobs, a false header,
-- and extra or truncated pairs cannot pass correspondence.
#guard [false,true].all fun large =>
  preflight large snap [] none && !preflight large snap [] (some (frame 7)) &&
    !preflight large snap [bad] (some (frame 7)) && !preflight large snap [u] none &&
    !preflight large snap [u] (some (2 :: (frame 7).tail)) &&
    !preflight large snap [u] (some ((frame 7) ++ [7,0])) &&
    !preflight large snap [u] (some [3,0,1,0,0])

-- The same normal pair as above, but neither source operand is normal.
-- Reusing the 3-pair trace or renaming only the heading must fail.
private def beta := ascii "def U:(fun (X:Type1) => X) Type:=(fun (Y:Type) => Y) Prop"
private def redex (n : Nat) := [0,n+1,3,0,1,1,5,0,0,n,6,0]
private def expanded := 13 :: (redex 1 ++ redex 0 ++ [7,0])

#guard [false,true].all fun large =>
  let test := fun name w =>
    let job : ProofJobs.Module := ⟨1,[70],[⟨3,[[name]],beta⟩]⟩
    ProofGate.replay large [([82],[70,10] ++ beta)] snap ⟨job.bytes,1,[],[],some w⟩
  test 85 expanded && !test 85 (frame 7) && !test 86 expanded

private def quoted : Lines := [
  ⟨[66],ascii "def B:Type4:=forall (X:Type2) (L:Type3), (X -> X) -> (X -> X) -> X -> (X -> L -> L) -> L -> L",.term⟩,
  ⟨[81],ascii "def Q:B:=(fun (a:B) (b:B) => @source) @source @payload",.term⟩]

-- Both uses of the same selector survive in the raw syntax even though
-- reduction erases both arguments. A different snapshot cannot reuse it.
#guard Id.run do
  let data : TermQuote.Snapshot := ⟨[0,2,0,0],[70],[0x80ff0001,0,0x73]⟩
  let some f := TermSource.parse .hosted (TermQuote.expand data) (text quoted) | return false
  return f.rows.map TermSource.Row.selectors == [[],[1,1,2]] &&
    check true data quoted (some f.words) &&
    !preflight true {data with payload := [0x80ff0001,0]} quoted (some f.words)

end FormLang.Stage2.ProofTerms.Tests
