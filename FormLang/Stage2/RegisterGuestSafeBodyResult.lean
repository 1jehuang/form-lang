import FormLang.Stage2.RegisterGuestExprSpec
import FormLang.Stage2.RegisterGuestSafeBodyTest
import FormLang.Stage2.RegisterGuestSafeVectorTransfer

/-! Each expression's saved mode selects a particular continuation. The
scalar store and comparison continuations can request a second expression.
No parser or successful-expression premise is needed for either call. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Body

variable {heap stop base mode : Nat} {s : St}

theorem assignment (h : Frame heap stop base s) (selected : s.regs R.mode = mode)
    (value : ExprCut heap stop base mode) : Guard B.assignment s := by
  have := h.pBound
  refine .check (by reg_bounds) ?_
  intro ok
  have tag : s.mem (s.regs R.p) = 61 := Decidable.of_not_not (of_decide_eq_false ok)
  exact .assign (by reg_bounds) (.label (value (h.step (h.more (by omega))) selected))

private theorem scalar_store (h : Frame heap stop base s) (room : s.regs R.p + 3 ≤ stop)
    (value : ExprCut heap stop base 2) : Guard B.scalar_store s := by
  have := h.pBound
  exact .assign (by reg_bounds) (.assign trivial (.assign trivial
    (.jump (l := .assignment) (assignment (h.step room) rfl value))))

/-- Reaching a vector store needs three whole tokens: `]`, `=` and the
vector name. The final nonzero tag is what justifies the last advance. -/
theorem address (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (start : s.regs R.start ≤ 2000000) (next : Next heap stop base)
    (value : ExprCut heap stop base 2) : Guard B.address s := by
  have := h.pBound
  refine .check (by reg_bounds) (fun close => .check (by reg_bounds) (fun eq => ?_))
  have bracket : s.mem (s.regs R.p) = 93 := Decidable.of_not_not (of_decide_eq_false close)
  have equal : s.mem (s.regs R.p+3) = 61 := Decidable.of_not_not (of_decide_eq_false eq)
  have first := h.more (by omega)
  have second := (h.step first).more (show s.mem (s.regs R.p+3) ≠ 0 by omega)
  let t := setReg s R.name (s.mem (s.regs R.p+6))
  have scalar := scalar_store (s := t) h first value
  refine .assign (by reg_bounds) (.branch (l := .scalar_store) ⟨trivial,trivial⟩
    (fun _ => scalar) ?_)
  intro high
  have name : 2000000 ≤ s.mem (s.regs R.p+6) := Nat.le_of_not_lt (of_decide_eq_false high)
  have src := h.step6 second
  have named : Node heap (s.mem (s.regs R.p+6)) := src.node name
  have bound : t.regs R.name + 5 ≤ heap := named.2.1
  have := h.tape.heap_hi
  have third := src.more (show s.mem (s.regs R.p+6) ≠ 0 by omega)
  change Guard (.branch _ _ :: _) t
  exact .branch (l := .vector_store) (by reg_bounds)
    (fun _ => vector_store h small start named third next) (fun _ => .label scalar)

/-- Standalone assignments fall through to `copy`. Every other mode
branches to the existing expression exit, before any memory operations. -/
def exitAt (mode : Nat) := if mode = 0 then B.copy else exprExit mode

private theorem result (limit : mode ≤ 6) (selected : s.regs R.mode = mode)
    (go : Guard (exitAt mode) s) : Guard B.result s := by
  by_cases a : mode = 1
  · subst a; exact .yes (l := .address) ⟨trivial,trivial⟩ (decide_eq_true selected) go
  refine .no (l := .address) ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.mode ≠ 1 by omega)) ?_
  by_cases b : mode = 2
  · subst b; exact .yes (l := .store) ⟨trivial,trivial⟩ (decide_eq_true selected) go
  refine .no (l := .store) ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.mode ≠ 2 by omega)) ?_
  by_cases c : mode = 3
  · subst c; exact .yes (l := .comparison) ⟨trivial,trivial⟩ (decide_eq_true selected) go
  refine .no (l := .comparison) ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.mode ≠ 3 by omega)) ?_
  by_cases d : mode = 4
  · subst d; exact .yes (l := .test) ⟨trivial,trivial⟩ (decide_eq_true selected) go
  refine .no (l := .test) ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.mode ≠ 4 by omega)) ?_
  by_cases e : mode = 5
  · subst e; exact .yes (l := .vector_load) ⟨trivial,trivial⟩ (decide_eq_true selected) go
  refine .no (l := .vector_load) ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.mode ≠ 5 by omega)) ?_
  by_cases f : mode = 6
  · subst f; exact .yes (l := .broadcast) ⟨trivial,trivial⟩ (decide_eq_true selected) go
  refine .no (l := .broadcast) ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.mode ≠ 6 by omega)) ?_
  rw [show mode = 0 by omega] at go
  exact go

/-- The operation selected by the calling statement supplies the sole
continuation needed at the expression's dispatch point. -/
theorem resultCut (limit : mode ≤ 6) (go : ∀ {t}, Frame heap stop base t →
    t.regs R.pc ≤ 75700 → t.regs R.start ≤ 2000000 → Guard (exitAt mode) t) :
    ResultCut heap stop base mode := by
  intro t h small start selected
  exact result limit selected (go h small start)

end FormLang.Stage2.RegisterGuest.Safety.Body
