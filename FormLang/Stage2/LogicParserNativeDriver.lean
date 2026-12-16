import FormLang.Stage2.LogicParserNative
import FormLang.Stage2.LogicParserGuestChecker
import FormLang.Stage2.ProofDriver

/-!
# Slot 12 as observed by the proof driver

The caller supplies the private ABI, the staged input, and the identity of
the returned guest window with its port observation. This is not a proof
of the host's reset or invocation service. No equality of RAM outside the
guest, successful precheck, or agreement with an expected frame is needed.
-/
namespace FormLang.Stage2
open LinuxSeed ProofJobs
open LinuxExec (Window State Entry view Steps returnIP)

namespace LogicParserGuest
open ProofDriver

variable {bs : Artifact.Bytes} {h : RAM} {io : Ports} {j : Job}
  {w : Window} {x y : State} {start n : Nat}

/-- The observable version of `Fetched`: canonical input, the actual
extracted code, a full ISA execution, and every in-range output cell.
In particular the driver reads exactly the published frame, using the
reported length even on rejection. -/
theorem driver_trace (verified : verify bs = true) (kind : j.kind = 4)
    (valid : j.valid (large (h 12012)) = true) (entry : Entry w x)
    (input : Same (view w x).mem (parserInput h j))
    (checked : TermGuest.checkAdds bs w.env n start x = true)
    (addr : address bs (parser j.kind) = some (imageBase+start))
    (steps : Steps bs w.env start x returnIP y n) (output : Same (parsed h io j) (view w y).mem) :
    Report j.text (parsed h io j) ∧ ∃ s t c,
      s.mem = parserInput h j ∧ Same (parsed h io j) t.mem ∧ LinuxExec.Returned w x t y start ∧
      extract bs (parser j.kind) = some program.code ∧
      Isa.StepsF (Isa.fetchW (Isa.loadImg s.mem 0 (Isa.assemble program.code)) 0 program.code.length)
        0 s program.code.length t c ∧
      frame h io j = read t.mem 1048576 (t.mem 524287) := by
  let s : Isa.MSt := ⟨(view w x).regs,parserInput h j⟩
  have rel : LinuxExec.Rel w x s x := ⟨entry,entry.rel.regs,input,entry.rel.keep,entry.rel.frame⟩
  have data : SelfHost.At s.mem 524288 (j.text ++ [0]) := special_input.1 kind
  obtain ⟨cap,nz⟩ := packet_bounds kind valid
  obtain ⟨_,_,g⟩ := verified_guest verified
  rw [kind] at addr
  have safe : Safe s := (g.at_address addr).safe_of_check verified rel steps checked
  have trace := trace_of_return verified rel safe data cap nz addr steps
  obtain ⟨t,c,path,post,_,_,out⟩ := trace.result
  have same : Same (parsed h io j) t.mem := fun i hi => (output i hi).trans (post.ram i hi)
  have startAt : src j = 1048576 := by rw [src,kind]; rfl
  refine ⟨out.window fun i hi => same i (Nat.lt_trans hi (by decide : 2073154 < guestWords)),
    s,t,c,rfl,same,post,by rw [kind]; exact trace.extract,path,?_⟩
  have len := out.length
  have words : SelfHost.At (parsed h io j) (src j) (read t.mem 1048576 (t.mem 524287)) := by
    rw [startAt]
    apply SelfHost.Stage1.At_frame read_at
    intro i _ hi
    rw [read_length] at hi
    exact same i (by unfold guestWords; omega)
  exact frame_eq words (by rw [read_length]; exact same _ (by decide))

/-- The actual physical return, with no arithmetic or memory-range premise.
An ADD carry is located in this execution, not a hypothetical trace. -/
theorem driver_report_or_wrapped (verified : verify bs = true) (kind : j.kind = 4)
    (valid : j.valid (large (h 12012)) = true) (entry : Entry w x)
    (input : Same (view w x).mem (parserInput h j))
    (addr : address bs (parser j.kind) = some (imageBase+start))
    (steps : Steps bs w.env start x returnIP y n) (output : Same (parsed h io j) (view w y).mem) :
    Report j.text (parsed h io j) ∨ TermGuest.Wrapped bs w.env start x n y := by
  cases checked : TermGuest.checkAdds bs w.env n start x with
  | false => exact .inr (TermGuest.wrap_of_check steps checked)
  | true => exact .inl (driver_trace verified kind valid entry input checked addr steps output).1

end LogicParserGuest

namespace ProofDriver
open LogicParserGuest (Report Published driver_trace)

variable {bs : Artifact.Bytes} {h : RAM} {io : Ports} {j : Job}

private theorem walk_valid {big : Bool} {expected fuel total prior : Nat}
    {call : Job → Option Fault} {raw : Cells} :
    (walk big expected call fuel raw total prior).seen.all (Job.valid big) = true := by
  induction fuel generalizing raw total prior with
  | zero =>
    cases raw with
    | nil => rw [walk,finish]; split <;> rfl
    | cons => rfl
  | succ n ih =>
    cases raw with
    | nil => rw [walk,finish]; split <;> rfl
    | cons k xs =>
      rw [walk]
      cases head : pull big expected total (k :: xs) with
      | none => rfl
      | some pair =>
        obtain ⟨job,rest⟩ := pair
        have valid := (pull_iff.mp head).2.1
        dsimp only
        cases call job with
        | some => exact Bool.and_eq_true_iff.mpr ⟨valid,rfl⟩
        | none => exact Bool.and_eq_true_iff.mpr ⟨valid,ih⟩

/-- Even a malformed suffix or a failing parser leaves only valid jobs
in the invocation prefix. No `Input` or final verdict is needed. -/
theorem seen_valid (hit : j ∈ (run h io).seen) : j.valid (large (h 12012)) = true := by
  unfold run at hit
  split at hit
  · exact List.all_eq_true.mp walk_valid j hit
  · contradiction

/-- Only actual parser invocations, including the first failing one. The
ADD check reads the same native execution, not the parser's status bit. -/
def LogicCalls (bs : Artifact.Bytes) (h : RAM) (io : Ports) : Prop :=
  ∀ j ∈ (run h io).seen, j.kind = 4 → ∃ w x start n y,
    Entry w x ∧ Same (view w x).mem (parserInput h j) ∧
    TermGuest.checkAdds bs w.env n start x = true ∧
    address bs (parser j.kind) = some (imageBase+start) ∧
    Steps bs w.env start x returnIP y n ∧ Same (parsed h io j) (view w y).mem

/-- One executable pass from the initial state suffices. The count is
checked against the precise return boundary, not used as an upper bound. -/
theorem LogicCalls.replay_iff (verified : verify bs = true) :
    LogicCalls bs h io ↔ ∀ j ∈ (run h io).seen, j.kind = 4 → ∃ w x start n y,
      Entry w x ∧ Same (view w x).mem (parserInput h j) ∧
      address bs (parser j.kind) = some (imageBase+start) ∧
      TermGuest.replay bs w.env n start x = some y ∧ Same (parsed h io j) (view w y).mem := by
  constructor
  · intro calls j hit kind
    obtain ⟨_,_,_,_,_,entry,input,checked,addr,steps,output⟩ := calls j hit kind
    have clean := ((TermGuest.checkAdds_iff verified).mp checked).2
    exact ⟨_,_,_,_,_,entry,input,addr,(TermGuest.replay_iff verified).mpr ⟨steps,clean⟩,output⟩
  · intro calls j hit kind
    obtain ⟨_,_,_,_,_,entry,input,addr,check,output⟩ := calls j hit kind
    obtain ⟨steps,clean⟩ := (TermGuest.replay_iff verified).mp check
    exact ⟨_,_,_,_,_,entry,input,(TermGuest.checkAdds_iff verified).mpr ⟨⟨_,steps⟩,clean⟩,
      addr,steps,output⟩

theorem LogicCalls.report (calls : LogicCalls bs h io) (verified : verify bs = true)
    (hit : j ∈ (run h io).seen) (kind : j.kind = 4) : Report j.text (parsed h io j) := by
  obtain ⟨_,_,_,_,_,entry,input,checked,addr,steps,output⟩ := calls j hit kind
  exact (driver_trace verified kind (seen_valid hit) entry input checked addr steps output).1

/-- Either parser diagnostic 2, or the checker is called on the exact
restaged publication with its source split, script and represented root.
This does not assert acceptance by the deduction checker. -/
theorem LogicCalls.outcome (calls : LogicCalls bs h io) (verified : verify bs = true)
    (hit : j ∈ (run h io).seen) (kind : j.kind = 4) :
    let m := parsed h io j
    let w := frame h io j
    (m 524286 ≠ 0 ∧ m 524287 = 0 ∧ precheck h io j = 2 ∧ attempt h io j = some ⟨2,4,m 524286,1⟩) ∨
    (Called h io j ∧ Fresh (restore h w) (h 12012) w ∧ LogicGuest.Framed w ∧
      ∃ g sc claim ind steps, j.text = g ++ 10 :: sc ∧ LogicSource.Parsed g sc claim ind steps ∧
        LogicSource.Numbered 0 steps ∧ LogicCheck.script w = some steps ∧ Published w claim ind steps) := by
  have out := calls.report verified hit kind
  have guard := out.guard kind
  by_cases ok : parsed h io j 524286 = 0
  · rw [ite_eq_left ok] at guard
    exact .inr ⟨⟨hit,guard⟩,out.checker kind guard⟩
  · rw [ite_eq_right ok] at guard
    exact .inl ⟨ok,(out.resolve_right fun good => ok good.1).2,guard,by simp [attempt,guard,kind]⟩

end ProofDriver
end FormLang.Stage2
