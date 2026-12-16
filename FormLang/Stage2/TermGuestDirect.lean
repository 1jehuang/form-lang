import FormLang.Stage2.TermGuestDispatch

/-!
# Action entry and stores on the two non-calling stack paths

The source executes the loads *after* preceding stores. The stack/context
separation and the type pointer from the layout justify reading old values.
-/
namespace FormLang.Stage2.TermGuest
open TermHeap TermMemo

def bank (s : St) : Regs := ⟨s.regs R.globals,s.regs R.ctx,s.regs R.floor,s.regs R.sp⟩

structure Active (s : St) (w : World) (σ : TermKernel.State) (d : Nat) : Prop extends Loaded s w where
  layout : Layout w σ d
  eq : bank s = regs σ
  cap : σ.sp ≤ 524282
  k : s.regs R.k = 1600000

def afterOp (op : Nat) := if op < 7 then B.read else B.boundary

/-- `Action` is an output of an execution, with the words from `read` as
its inputs. On success these are the actual remaining fuel and cursors. -/
def Worked (p : Cursor) (s : St) (w : World) :=
  Rejected p s ∨ Overflow p s ∨ ∃ t u r c,
    Run p s (afterOp (s.regs R.op)) t ∧
    Action w (bank s) (s.regs R.op) (s.regs R.arg) u r c ∧ c ≤ s.regs R.fuel ∧
    AtRead t u r (s.regs R.pc) (s.regs R.endPC) (s.regs R.fuel-c)

variable {s : St} {w : World} {σ : TermKernel.State} {d : Nat} {p q : Cursor}

theorem Worked.pre (head : Run p s q s) (tail : Worked q s w) : Worked p s w := by
  rcases tail with ⟨_,bad,g⟩|⟨_,_,_,wide,lt⟩|⟨_,_,_,_,done,post⟩
  · exact .inl ⟨_,head.trans bad,g⟩
  · exact .inr (.inl ⟨_,_,_,head.trans wide,lt⟩)
  · exact .inr (.inr ⟨_,_,_,_,head.trans done,post⟩)

namespace Active
variable (h : Active s w σ d)
include h

theorem sp : s.regs R.sp = σ.sp := congrArg Regs.sp h.eq
theorem ctx : s.regs R.ctx = context σ.binders := congrArg Regs.ctx h.eq
theorem floor : s.regs R.floor = σ.floor := congrArg Regs.floor h.eq
theorem globals : s.regs R.globals = σ.globals.length := congrArg Regs.globals h.eq

theorem global_run (op : s.regs R.op = 2) : Worked B.globalVar s w := by
  let i := s.regs R.arg
  by_cases nz : i = 0
  · exact .inl ⟨s,.yes (decide_eq_true nz) .refl,rfl⟩
  by_cases large : i > s.regs R.globals
  · exact .inl ⟨s,.no (decide_eq_false nz) (.yes (decide_eq_true large) .refl),rfl⟩
  let p := 9998+i+i
  let sp := s.regs R.sp
  let a := store (setReg s R.p p) sp (s.mem p)
  let t := setReg (store a (sp+1) (a.mem (p+1))) R.sp (sp+2)
  have high : s.regs R.globals ≤ 16384 := h.globals.symm ▸ h.layout.globalCap
  have low : 100000 ≤ sp := by unfold sp; rw [h.sp]; exact sp_min σ
  have unmodified : a.mem (p+1) = s.mem (p+1) := ite_eq_right (by unfold p; omega)
  refine .inr (.inr ⟨t,copyGlobal w sp i,(bank s).push,0,?_,?_,Nat.zero_le _,
    ⟨⟨?_,h.heap,h.slots⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h.k⟩⟩)
  · rw [op]
    exact .no (decide_eq_false nz) (.no (decide_eq_false large)
      (.assign (.store (.store (.assign (.jump .refl))))))
  · rw [op]; exact .global nz (Nat.le_of_not_lt large)
  · change Isa.upd (Isa.upd s.mem sp (s.mem p)) (sp+1) (a.mem (p+1)) = _
    rw [unmodified,h.mem]; rfl

/-- Both `open` and the Pi branch interpret the word immediately above
an occupied term as a type pointer. This also bounds the level address. -/
theorem top_type (guard : s.regs R.floor+2 ≤ s.regs R.sp) :
    Ptr w.len (s.mem (s.regs R.sp-2+1)) := by
  rw [h.sp,h.mem]
  rw [h.sp,h.floor] at guard
  obtain ⟨ds,bs,_|⟨e,es⟩⟩ := σ
  · simp [TermKernel.State.sp] at guard; omega
  · change Ptr w.len (w.mem (above (floorOf bs) (e::es)-2+1))
    rw [above_cons,Nat.add_sub_cancel]
    exact h.layout.stack.1.type.ptr

theorem open_run (op : s.regs R.op = 3) (arg : s.regs R.arg = 0) : Worked B.openBinder s w := by
  by_cases short : s.regs R.sp < s.regs R.floor+2
  · exact .inl ⟨s,.yes (decide_eq_true short) .refl,rfl⟩
  by_cases deep : s.regs R.ctx ≥ 74576
  · exact .inl ⟨s,.no (decide_eq_false short) (.yes (decide_eq_true deep) .refl),rfl⟩
  let sp := s.regs R.sp-2
  let p := s.mem (sp+1)
  let ctx := s.regs R.ctx
  let cut := setReg (setReg s R.sp sp) R.p p
  by_cases bad : s.mem p ≠ 0
  · exact .inl ⟨cut,.no (decide_eq_false short) (.no (decide_eq_false deep)
      (.assign (.assign (.yes (decide_eq_true bad) .refl)))),rfl⟩
  let a := store cut ctx (s.regs R.floor)
  let b := store a (ctx+1) (a.mem sp)
  let t := setReg (setReg (store b (ctx+2) (b.mem (p+1))) R.ctx (ctx+3)) R.floor sp
  have guard := Nat.le_of_not_lt short
  have base : 100000 ≤ s.regs R.floor := h.floor.symm ▸ floor_min σ.binders
  have level : 2600000 ≤ p := (h.top_type guard).range.1
  have domain : a.mem sp = s.mem sp := ite_eq_right (by unfold sp ctx; omega)
  have kept : b.mem (p+1) = s.mem (p+1) :=
    (ite_eq_right (by unfold ctx; omega : p+1 ≠ ctx+1)).trans (ite_eq_right (by unfold ctx; omega))
  refine .inr (.inr ⟨t,opened w (bank s),(bank s).enter,0,?_,?_,Nat.zero_le _,
    ⟨⟨?_,h.heap,h.slots⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h.k⟩⟩)
  · rw [op]
    exact .no (decide_eq_false short) (.no (decide_eq_false deep) (.assign (.assign
      (.no (decide_eq_false bad) (.store (.store (.store (.assign (.assign (.jump .refl))))))))))
  · rw [op,arg]
    apply Action.bind guard (Nat.lt_of_not_ge deep)
    rw [← h.mem]
    change s.mem p = 0; omega
  · change Isa.upd (Isa.upd (Isa.upd s.mem ctx (s.regs R.floor)) (ctx+1) (a.mem sp))
      (ctx+2) (b.mem (p+1)) = _
    rw [kept,domain]; unfold p; rw [h.mem]; rfl

end Active
end FormLang.Stage2.TermGuest
