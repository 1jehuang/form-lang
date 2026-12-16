import FormLang.Stage2.TermGuestClose
import FormLang.Stage2.TermGuestCommit

/-!
# Discharge the guest's action boundary on the two words just fetched

Only the actual continuation dispatcher can supply a successful `Push`.
The last two opcodes return at `boundary` rather than bypassing the
watermark test. This file does not assume success of any action.
-/
namespace FormLang.Stage2.TermGuest
open TermHeap TermMemo

variable {s : St} {w : World} {σ : TermKernel.State} {d pc stop fuel : Nat}

private theorem select_run {p q : Cursor} {guard : Prop} [Decidable guard]
    (yes : guard → Worked p s w) (no : ¬guard → Worked q s w) :
    Worked (if guard then p else q) s w := by
  split
  · exact yes (by assumption)
  · exact no (by assumption)

theorem Active.dispatch (h : Active s w σ d) (calls : CallCut) : Worked B.dispatch s w := by
  refine Worked.pre (dispatch_run s) ?_
  unfold destination
  refine select_run (h.universe_run calls) fun nonzero => ?_
  refine select_run (h.local_run calls) fun notLocal => ?_
  refine select_run h.global_run fun notGlobal => ?_
  refine select_run (fun _ => .inl ⟨s,.refl,rfl⟩) fun zero => ?_
  have arg : s.regs R.arg = 0 := by omega
  refine select_run (fun cmd => h.open_run cmd arg) fun notOpen => ?_
  refine select_run (fun bound => h.close_run calls (by omega) arg) fun large => ?_
  refine select_run (fun cmd => h.app_run calls cmd arg) fun notApply => ?_
  refine select_run (fun _ => .inl ⟨s,.refl,rfl⟩) fun valid => ?_
  by_cases defn : s.regs R.op = 7
  · exact h.commit_run .defn defn arg
  · exact h.commit_run .thm (show s.regs R.op = 8 by omega) arg

theorem AtRead.bank_eq {r : Regs} (h : AtRead s w r pc stop fuel) : bank s = r := by
  unfold bank; rw [h.globals,h.ctx,h.floor,h.sp]

theorem AtRead.action (h : AtRead s w (regs σ) pc stop fuel) (calls : CallCut)
    (layout : Layout w σ d) (more : pc ≠ stop) (room : σ.sp ≤ 524282) :
    Rejected B.read s ∨ Overflow B.read s ∨ ∃ t u q c,
      Run B.read s (afterOp (w.mem pc)) t ∧ Action w (regs σ) (w.mem pc) (w.mem (pc+1)) u q c ∧
      c ≤ fuel ∧ AtRead t u q (pc+2) stop (fuel-c) := by
  obtain ⟨fetch,next,op,arg⟩ := h.pair more room
  have active : Active (fetched s) w σ d := ⟨next.toLoaded,layout,next.bank_eq,room,next.k⟩
  rcases active.dispatch calls with ⟨_,bad,g⟩|⟨_,_,_,wide,big⟩|⟨t,u,q,c,run,action,paid,out⟩
  · exact .inl ⟨_,fetch.trans bad,g⟩
  · exact .inr (.inl ⟨_,_,_,fetch.trans wide,big⟩)
  rw [op] at run
  rw [op,arg,next.bank_eq] at action
  rw [next.fuel] at paid
  rw [next.pc,next.stop,next.fuel] at out
  exact .inr (.inr ⟨t,u,q,c,fetch.trans run,action,paid,out⟩)

end FormLang.Stage2.TermGuest
