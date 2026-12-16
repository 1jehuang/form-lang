import FormLang.Stage2.LogicFormulaGuestJoin

/-!
# The precedence induction

A right child of `&` stops at `->`. All other child forms also consume
implications. Since the right side is read at the *same* precedence, one
binary join suffices at each level. The return word facts below establish
that the next visit to `suffix` has exactly this behavior on the machine.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics
open LogicSource (Scope)

variable {addr : Names} {d : Pass} {sc : Scope} {xs : List Raw} {s : St} {f : Table} {n : Nat}

private theorem tight (C : Context addr) (rec : Climber addr n)
    (m : Input addr d sc xs s f) (l : Level (n+1) s) (ok : ¬Rejected B.formula s) :
    ∃ t g x ys, Run B.formula s B.suffix t ∧
      Parsed addr d (n+1) sc .tight xs x ys s t f g ∧ word t ≠ 38 := by
  obtain ⟨t,g,x,ys,run,lhs⟩ := primary C rec m l ok
  by_cases amp : word t = 38
  · obtain ⟨more,rfl⟩ := lhs.out.tape.mark C.dict (t := .amp) rfl amp
    obtain ⟨u,h,y,zs,right,rhs⟩ := binary C rec lhs.out (l.same lhs.stack) (noReject ok run)
      lhs.value (tag := 2) (.inr rfl) (conj_run amp)
    exact ⟨u,h,.conj x y,zs,run.trans right,lhs.conj rhs,rhs.stop.1⟩
  exact ⟨t,g,x,ys,run,lhs.single amp,amp⟩

private theorem climb_succ (C : Context addr) (rec : Climber addr n) : Climber addr (n+1) := by
  intro d sc xs s f m l ok
  obtain ⟨t,g,x,ys,run,lhs,noAmp⟩ := tight C rec m l ok
  have topEq := lhs.toStay.top_eq l
  by_cases pending : top s = 2
  · have done : top t = 2 := topEq.trans pending
    rw [priority,ite_eq_left pending]
    exact ⟨t,g,x,ys,run.trans (return_run noAmp (.inr done)),lhs,noAmp,.inr pending⟩
  rw [priority,ite_eq_right pending]
  by_cases arrow : word t = 45
  · obtain ⟨more,rfl⟩ := lhs.out.tape.mark C.dict (t := .arrow) rfl arrow
    have loose : top t ≠ 2 := by rwa [topEq]
    obtain ⟨u,h,y,zs,right,rhs⟩ := binary C rec lhs.out (l.same lhs.stack) (noReject ok run)
      lhs.value (tag := 1) (.inl rfl) (imp_run arrow loose)
    have noArrow := rhs.stop.2.resolve_right (by decide)
    exact ⟨u,h,.imp x y,zs,(run.trans right).trans (return_run rhs.stop.1 (.inl noArrow)),
      lhs.imp rhs,rhs.stop.1,.inl noArrow⟩
  exact ⟨t,g,x,ys,run.trans (return_run noAmp (.inl arrow)),lhs.stop arrow,noAmp,.inl arrow⟩

/-- For *every* valid raw entry tape, either the guest can reject or it
returns with a typed syntax witness for its consumed portion. No grammar
or successful parsing assumption appears at entry. -/
theorem formula (C : Context addr) (n : Nat) : Climber addr n := by
  induction n with
  | zero =>
    intro d sc xs s f m l ok
    have := depth_guard m.pending ok
    have := l.depth
    omega
  | succ n ih => exact climb_succ C ih

end FormLang.Stage2.LogicParserGuest.Climb
