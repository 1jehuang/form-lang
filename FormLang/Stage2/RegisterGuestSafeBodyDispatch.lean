import FormLang.Stage2.RegisterGuestSafeBodyResult
import FormLang.Stage2.RegisterGuestSafeVector

/-! The first nonzero word is inspected as a tag. Only a name tag can
select a binding, jump, condition, or assignment. Labels update the last
cell of an allocated node, leaving both the code prefix and tape intact. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Body

variable {heap stop base : Nat} {s : St}

/-- Specialize the expression proof to the particular return site.
In particular the first operand can request the second, not vice versa. -/
def Expressions (heap stop base : Nat) := ∀ {mode},
  ResultCut heap stop base mode → ExprCut heap stop base mode

private theorem label (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75536)
    (named : Node heap (s.regs R.name)) (room : s.regs R.p + 6 ≤ stop)
    (next : Next heap stop base) : Guard B.label s := by
  have := h.pBound
  have := h.tape.heap_hi
  have := named.1
  have := named.2.1
  let t := store s (s.regs R.name + 4) (s.regs R.pc)
  have out : Frame heap stop base t :=
    ⟨h.tape.label named small,h.code.put (.inr (by omega)) h.pcAlign,h.lo,h.hi,h.aligned,
      h.moved,h.pcLo,h.pcAlign,h.cursorLo,h.budget,h.count⟩
  refine .skip (by reg_bounds) (.skip (by reg_bounds) (.store (by reg_bounds)
    (.assign (by reg_bounds) (.jump (l := .next_line) (next (out.step6 room) ?_)))))
  change s.regs R.pc ≤ 75800
  omega

private theorem store_address (h : Frame heap stop base s) (room : s.regs R.p + 3 ≤ stop)
    (next : Next heap stop base) (expr : Expressions heap stop base) : Guard B.store_address s := by
  have := h.pBound
  have value : ExprCut heap stop base 2 := expr (resultCut (mode := 2) (by decide)
    fun fr small _ => store_result fr small next)
  have addr : ExprCut heap stop base 1 := expr (resultCut (mode := 1) (by decide)
    fun fr small start => address fr small start next value)
  exact .assign trivial (.assign (by reg_bounds) (.jump (l := .expression) (addr (h.step room) rfl)))

private theorem condition (h : Frame heap stop base s) (room : s.regs R.p + 3 ≤ stop)
    (next : Next heap stop base) (expr : Expressions heap stop base) : Guard B.condition s := by
  have := h.pBound
  have rhs : ExprCut heap stop base 4 := expr (resultCut (mode := 4) (by decide)
    fun fr small _ => test fr small next)
  have lhs : ExprCut heap stop base 3 := expr (resultCut (mode := 3) (by decide)
    fun fr _ _ => comparison fr rhs)
  exact .assign trivial (.assign (by reg_bounds) (.skip (by reg_bounds)
    (.jump (l := .expression) (lhs (h.step room) rfl))))

private theorem scalar_assignment (h : Frame heap stop base s) (named : Node heap (s.regs R.name))
    (room : s.regs R.p + 3 ≤ stop) (next : Next heap stop base) (expr : Expressions heap stop base) :
    Guard B.scalar_assignment s := by
  have := h.pBound
  have := h.tape.heap_hi
  have := named.2.1
  have value : ExprCut heap stop base 0 := expr (resultCut (mode := 0) (by decide)
    fun fr small _ => copy fr small next)
  exact .assign (by reg_bounds) (.assign trivial (.assign (by reg_bounds)
    (.jump (l := .assignment) (assignment (h.step room) rfl value))))

private theorem named_dispatch (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75536)
    (named : Node heap (s.regs R.name)) (room : s.regs R.p + 3 ≤ stop)
    (next : Next heap stop base) (expr : Expressions heap stop base) : Guard (B.dispatch.drop 3) s := by
  have := h.pBound
  have := h.tape.heap_hi
  have := named.2.1
  refine .branch (l := .label) (by reg_bounds) ?_ (fun _ => ?_)
  · intro hit
    have colon : s.mem (s.regs R.p + 3) = 58 := of_decide_eq_true hit
    have more := (h.step room).more (show s.mem (s.regs R.p+3) ≠ 0 by omega)
    exact label h small named more next
  refine .branch (l := .jump) (by reg_bounds) (fun _ => jump h (by omega) room next) (fun _ => ?_)
  refine .branch (l := .condition) (by reg_bounds) (fun _ => condition h room next expr)
    (fun _ => .skip (by reg_bounds) ?_)
  have load : ExprCut heap stop base 5 := expr (resultCut (mode := 5) (by decide)
    fun fr pc start => vector_load fr pc start next)
  have scalar : ExprCut heap stop base 6 := expr (resultCut (mode := 6) (by decide)
    fun fr pc _ => broadcast fr pc next)
  exact .branch (l := .vector_assignment) (by reg_bounds)
    (fun _ => vector_assignment h (by omega) named room next load scalar)
    (fun _ => scalar_assignment h named room next expr)

theorem dispatch (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75536)
    (tag : s.regs R.name = s.mem (s.regs R.p)) (nz : s.regs R.name ≠ 0)
    (next : Next heap stop base) (expr : Expressions heap stop base) : Guard B.dispatch s := by
  have room := h.more fun eq => nz (tag.trans eq)
  refine .assign trivial (.branch (l := .store_address) ⟨trivial,trivial⟩
    (fun _ => store_address h room next expr) (fun _ => .check ⟨trivial,trivial⟩ ?_))
  intro ok
  have high : 2000000 ≤ s.regs R.name := Nat.le_of_not_lt (of_decide_eq_false ok)
  have named : Node heap (s.regs R.name) := by rw [tag] at high ⊢; exact h.node high
  exact named_dispatch h small named room next expr

end FormLang.Stage2.RegisterGuest.Safety.Body
