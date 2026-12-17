import FormLang.Stage2.RegisterGuestExprFrame

/-!
# The split write of an expression instruction

The assembler writes cells zero, two, three *before* choosing the value
of cell one. The branch reads the next token from this intermediate
memory. A load also pops its pending operation from that same memory.
-/
namespace FormLang.Stage2.RegisterGuest.ExprExec
open Isa SelfHost SelfHost.Stage1

variable {s t : St} {a n base dest op x y : Nat} {bind : Bool} {bs : List Basic}

def stage (s : St) (op x y : Nat) : St :=
  store (store (store s (s.regs R.pc) op) (s.regs R.pc + 2) x) (s.regs R.pc + 3) y

theorem stage_frame (s : St) (op x y i : Nat) (away : i < s.regs R.pc ∨ s.regs R.pc + 4 ≤ i) :
    (stage s op x y).mem i = s.mem i := by
  simp only [stage,store,upd]
  repeat rw [ite_eq_right (by omega)]

private def publish (s : St) (d : Nat) : St :=
  setReg (store s (s.regs R.pc + 1) d) R.pc (s.regs R.pc + 4)

private theorem write_slot (no : ¬(s.regs R.mode = 0 ∧ s.regs R.sp = 5200 ∧
    s.regs R.op = 0 ∧ s.mem (s.regs R.p) = 10)) :
    Run B.write_value s B.combine (publish s (s.regs R.item)) := by
  have put : Run B.write_slot s B.combine (publish s (s.regs R.item)) :=
    Run.store (Run.assign (Run.jump (l := .combine) Run.refl))
  by_cases m : s.regs R.mode = 0
  · refine Run.no (decide_eq_false (not_not_intro m)) ?_
    by_cases sp : s.regs R.sp = 5200
    · refine Run.no (decide_eq_false (not_not_intro sp)) ?_
      by_cases op : s.regs R.op = 0
      · have ne : s.mem (s.regs R.p) ≠ 10 := fun lf => no ⟨m,sp,op,lf⟩
        exact Run.no (decide_eq_false (not_not_intro op))
          (Run.yes (l := .write_slot) (decide_eq_true ne) put)
      · exact Run.yes (l := .write_slot) (decide_eq_true op) put
    · exact Run.yes (l := .write_slot) (decide_eq_true sp) put
  · exact Run.yes (l := .write_slot) (decide_eq_true m) put

private theorem write_value (sel : Select s 0 base dest bind) (item : s.regs R.item = base) :
    Run B.write_value s (written bind) (publish s dest) := by
  have test := sel.test
  rw [Nat.mul_zero,Nat.add_zero] at test
  rw [← sel.destEq]
  cases bind with
  | false =>
    rw [← item]
    exact write_slot (fun h => Bool.false_ne_true (test.mpr h))
  | true =>
    obtain ⟨m,sp,op,lf⟩ := test.mp rfl
    refine Run.no (decide_eq_false (not_not_intro m)) ?_
    refine Run.no (decide_eq_false (not_not_intro sp)) ?_
    refine Run.no (decide_eq_false (not_not_intro op)) ?_
    refine Run.no (decide_eq_false (not_not_intro lf)) ?_
    exact Run.store (Run.assign (Run.jump (l := .next_line) Run.refl))

private theorem publish_delta {i : Basic} (s : St) (enc : encode (.basic i) = [op,dest,x,y]) :
    Delta s (publish (stage s op x y) dest) a 0 [i] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro r free
    exact ite_eq_right (show r ≠ R.pc from fun eq => free (by rw [eq]; decide))
  · change At _ _ (encode (.basic i) ++ [])
    rw [enc]
    simp [At_cons,publish,stage,setReg,store,upd]; omega
  · intro j _ away
    change j < s.regs R.pc ∨ s.regs R.pc + 4 ≤ j at away
    exact (ite_eq_right (show j ≠ s.regs R.pc + 1 by omega)).trans (stage_frame _ _ _ _ _ away)

/-- The same cut is reached by a literal, a completed load, or the
arithmetic `combine` branch. Only the encoding and pre-staged path vary. -/
theorem Reduced.write {i : Basic} (r : Reduced s t n bs base (base+1))
    (run : Run B.atom s B.write_value (stage t op x y)) (sel : Select s n base dest bind)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (room : t.regs R.pc < 75672)
    (enc : encode (.basic i) = [op,dest,x,y]) :
    ∃ u, Run B.atom s (written bind) u ∧ Reduced s u n (bs ++ [i]) base (base+1) := by
  have here := sel.here r.toDelta lo room r.sp r.op
  have p := r.p
  have staged : Select (stage t op x y) 0 base dest bind := by
    refine ⟨?_, here.destEq⟩
    change bind = true ↔ t.regs R.mode = 0 ∧ t.regs R.sp = 5200 ∧ t.regs R.op = 0 ∧
      (stage t op x y).mem (t.regs R.p + 3*0) = 10
    rw [stage_frame _ _ _ _ _ (.inr (by omega))]
    exact here.test
  have put := write_value staged r.item
  exact ⟨_, run.trans put, r.toDelta.append (publish_delta t enc) pc,
    r.sp, r.op, r.dst, r.left, r.item, r.tmp⟩

end FormLang.Stage2.RegisterGuest.ExprExec
