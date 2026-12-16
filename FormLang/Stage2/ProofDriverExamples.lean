import FormLang.Stage2.ProofDriver
import FormLang.Stage2.TermHeapExamples

/-! Two kinds of controls. The term proof uses a real counted heap trace
on the exact checker RAM to show why source binding cannot be dropped.
The mixed-job regressions exercise caller behavior with scripted replies,
not proofs of the validity of their payloads or executions of the parsers. -/
namespace FormLang.Stage2.ProofDriver.Examples
open ProofJobs SelfHost
open ProofSource (ascii Decl Plan)

private def words := [3,0,1,0,0,7,0]
private def line (forged : Bool) : Decl :=
  ⟨[85],if forged then ascii "theorem U:Type by term Prop" else ascii "def U:Type:=Prop",.term⟩
private def files (forged : Bool) : ProofGate.Files :=
  [([82],ascii "import A\nF"),([65],(line forged).line)]
private def demo (forged : Bool) : Plan :=
  ⟨⟨[[70]],[line forged],[]⟩,[⟨line forged,[]⟩]⟩
private def job (forged : Bool) : Job := ⟨3,[[85]],(line forged).line⟩
private def snap : TermQuote.Snapshot := ⟨[],[70],[]⟩

private theorem source (big forged : Bool) : ProofGate.From big (files forged) (demo forged) := by
  apply ProofGate.plan_iff.mp
  cases big <;> cases forged <;> decide +kernel

private theorem binding (big forged : Bool) :
    ProofTerms.preflight big snap (ProofTerms.lines (demo forged)) (some words) = !forged := by
  cases big <;> cases forged <;> decide +kernel

private theorem image {m : RAM} (staged : At m 524288 words) :
    TermHeap.Regression.image m 7 = m := by
  simp only [words,SelfHost.Stage1.At_cons,Nat.reduceAdd] at staged
  funext a
  unfold TermHeap.Regression.image
  grind

private def reply (m : RAM) (j : Job) (w : Cells) (declared code : Nat) : RAM :=
  write (write m (src j) w) 524285 [declared,code,w.length]

private def termPorts (out : RAM) : Ports := fun j slot m =>
  if slot = 10 then reply m j words 1 0 else if slot = 11 then out else m

private theorem term_frame (h out : RAM) (forged : Bool) :
    frame h (termPorts out) (job forged) = words := by
  apply frame_eq
  · change At (reply _ _ _ _ _) (src (job forged)) words
    exact write_preserves write_at (.inr (by change 524285 + 3 ≤ 1048576; decide))
  · rfl

private theorem term_ok (h out : RAM) (forged : Bool) (n : out 524286 = 1) (bit : out 524287 = 1) :
    attempt h (termPorts out) (job forged) = none := by
  refine attempt_iff.mpr ⟨precheck_iff.mpr ⟨?_,rfl,?_⟩,bit,fun _ => n⟩
  · change 7 ≠ 0; decide
  · rw [term_frame]
    apply (term_guard rfl).mpr
    have ops := (scan_iff.mp (show scan words.tail = some 1 by rfl)).1
    have cap : 3 ≤ budget (large (h 12012)) := by cases large (h 12012) <;> decide
    exact ⟨by decide,rfl,by decide,cap,rfl,ops,rfl⟩

/-- The very same tag-7 commit and *real* successful heap execution can
be submitted against a theorem in place of the definition. The raw slot
21 verdict is 1 on both, but only the definition passes correspondence.
This holds for both profiles and every prior host RAM. -/
theorem source_cut (dirty : RAM) (big forged : Bool) :
    let p := demo forged
    let sel := if big then 524288 else 131072
    ProofGate.From big (files forged) p ∧ ∃ h io,
      prepare dirty sel 1 p.emit.bytes [] [] = some h ∧ Input h p.emit ∧
      (∀ bs, Returned bs h io) ∧ verdict h io = 1 ∧ authorize h io p = !forged := by
  intro p sel
  have profile : large sel = big := by cases big <;> rfl
  have root := source big forged
  refine ⟨root,?_⟩
  have dec : decode (large sel) 1 p.emit.bytes = some p.emit := by
    obtain ⟨_,plan⟩ := root
    rw [profile]
    exact plan.wire.mpr rfl
  obtain ⟨h,started,input,mode,_,snapshotEq⟩ := prepare_decode dirty dec (by decide : [].length ≤ 524288)
    (by decide : [].length ≤ 241664)
  have snapEq : snapshot h = snap := snapshotEq
  have fresh := checker_fresh (h := h) (w := words)
  obtain ⟨u,path,_,_,_,n,bit,_⟩ := TermHeap.Regression.physical_row (restore h words)
  rw [image fresh.input] at path
  let io := termPorts u.mem
  have jobs : p.emit.jobs = [job forged] := by
    cases forged <;> rfl
  have ok : verdict h io = 1 := by
    rw [input.verdict_iff,jobs]
    intro j hit
    cases List.mem_singleton.mp hit
    exact attempt_iff.mp (term_ok _ _ _ n bit)
  have seen := (input.all (verdict_iff.mp ok)).1
  rw [jobs] at seen
  refine ⟨h,io,started,input,?_,ok,?_⟩
  · intro bs
    have only : ∀ j, Called h io j → j = job forged := by
      intro j call
      have hit := call.1
      rw [seen] at hit
      exact List.mem_singleton.mp hit
    constructor
    · intro j hit tag
      rw [only _ hit] at tag
      simp [job] at tag
    · intro j hit _ _
      rw [only _ hit,show frame h io (job forged) = words from term_frame _ _ _]
      exact ⟨_,_,_,fun _ _ => rfl,path,fun _ _ => rfl⟩
  · rw [authorize,corresponds]
    have three : frames h io 3 = [words] := by
      rw [frames,seen]
      exact congrArg (fun w => [w]) (term_frame _ _ _)
    have four : frames h io 4 = [] := by rw [frames,seen]; rfl
    rw [ok]
    simp only [transcript,three,four,seen,snapEq,mode,profile]
    exact binding big forged

private def a : Job := ⟨5,[[65]],[65]⟩
private def l : Job := ⟨4,[[76]],[76]⟩
private def t : Job := ⟨3,[[84],[85]],[84,10,85]⟩
private def isa := [0,3,9,0]
private def mixed (sel expected : Nat) :=
  install (fun _ => 1) sel expected [70] (wire [a,l,t]) isa [0,99]

private def affine := [1,1,3,0,3,9,0,0,9]
private def logic := [1,524293,2,1,0,0,0,0]
private def terms := [2,7,999,8,7]

private inductive Case where
  | normal | badImage | badGoal | badOpcode | badDeclared | parseError | emptyReply
  | staleVerdict | shortCommit | indexTwo | outOfRange
  deriving DecidableEq

-- The scripted parsers require the exact NUL and span layout. The dirty
-- marker at 1111 and word after the reported frame must not reach a checker.
private def ports (sel : Nat) (test : Case) : Ports := fun j slot m =>
  let clean := m 1111 == 0 && m 524284 == sel && m 524286 == 0 && m 524287 == 0
  let give := fun input w declared code =>
    if clean && read m 524288 input.length == input then
      let dirty := Isa.upd (Isa.upd m 1111 99) (src j + w.length) 99
      reply dirty j w declared code
    else m
  let check := fun w n flag =>
    if clean && read m 524288 w.length == w && m (524288 + w.length) == 0 then
      write m 524286 [n,flag]
    else m
  match slot with
  | 14 => give [4,0,3,9,0,65,0] (if test = .badImage then affine.set 5 8 else affine) 0 0
  | 15 => check affine 0 1
  | 12 => give [76,0] (if test = .badGoal then logic.set 1 524294 else logic) 0 0
  | 13 => if test = .staleVerdict then m else check logic 0 1
  | 10 => if test = .emptyReply then m else
    give [84,10,85,0,4,0,3,9,0,1,70,2,0,99]
      (if test = .badOpcode then terms.set 1 9 else terms)
      (if test = .badDeclared then 1 else 2) (if test = .parseError then 9 else 0)
  | 11 => match test with
    | .shortCommit => check terms 1 1
    | .indexTwo => check terms 2 0
    | .outOfRange => check terms 3 0
    | _ => check terms 2 1
  | _ => m

-- `output_read` proves this is exactly the seven-cell readback for any
-- old destination. Evaluate the guest scripts once, not once per cell.
private def statusOf (sel : Nat) (test : Case) :=
  let h := mixed sel 4
  status (h 12000) (run h (ports sel test))

-- One verdict for all four names, including a two-name final term job.
-- A checker that returns without writing anything cannot reuse a stale 1.
#guard [131072,524288].all fun sel =>
  let h := mixed sel 4
  let ok := ports sel .normal
  let failed := run h (ports sel .staleVerdict)
  decide ((run h ok).seen = [a,l,t] ∧ failed.seen = [a,l]) &&
    (run h ok).total == 4 && failed.total == 1 &&
    frames h ok 5 == [affine] && frames h ok 4 == [logic] && frames h ok 3 == [terms] &&
    statusOf sel .normal == [1,0,0,0,0,0,0] &&
    statusOf sel .staleVerdict == [0,4,4,0,1,1000006,1] &&
    statusOf sel .parseError == [0,2,3,9,2,1000013,1] &&
    statusOf sel .emptyReply == [0,2,3,0,0,0,0] &&
    statusOf sel .indexTwo == [0,4,3,0,2,1000013,1] &&
    statusOf sel .outOfRange == [0,4,3,0,3,0,0] &&
    statusOf sel .badImage == [0,3,5,0,0,0,0] &&
    statusOf sel .badGoal == [0,3,4,0,0,0,0] &&
    [Case.badDeclared,.badOpcode,.shortCommit].all (fun c => statusOf sel c == [0,3,3,0,0,0,0])

-- One too many and one too few declarations fail differently: an early
-- heading failure versus the final count check after all successful calls.
#guard [131072,524288].all fun sel =>
  let io := ports sel .normal
  let small := run (mixed sel 3) io
  let extra := run (mixed sel 5) io
  let host := fun raw n => install (fun _ => 1) sel n [70] raw isa [0,99]
  decide (small.seen = [a,l] ∧ extra.seen = [a,l,t]) &&
    small.total == 2 && extra.total == 4 && verdict (mixed sel 3) io == 0 &&
    verdict (mixed sel 5) io == 0 && verdict (host [] 0) io == 1 &&
    verdict (host (wire [t,l]) 3) io == 0 && verdict (host ((wire [a]).dropLast) 1) io == 0 &&
    verdict (host (wire [l] ++ [0]) 1) io == 0 &&
    verdict (host [4,65,10,66,0,76,0] 2) io == 0 &&
    verdict (host [3,65,0,128,0] 1) io == 0 &&
    verdict (Isa.upd (mixed sel 4) 12014 241665) io == 0 &&
    verdict (Isa.upd (mixed sel 4) 12001 999999) io == 0

-- The old parser contents are not even observable at a short restage.
theorem short_after_long (dirty : RAM) (short long : Cells) (i : Nat)
    (past : short.length ≤ i) :
    restore (save dirty long) short (524288+i) = 0 :=
  checker_fresh.clean _ (by omega) (.inr (by omega))

end FormLang.Stage2.ProofDriver.Examples
