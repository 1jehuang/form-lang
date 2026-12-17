import FormLang.Stage2.ImportsGuestSafeVisit

/-! Lookup dispatches on the actual node tag. Both the cached arm and the
missing-name copy must preserve the saved cursor. Only the unmarked,
nonzero-source arm pushes a frame or withdraws a ticket. -/
namespace FormLang.Stage2.ImportsGuest.Safety

variable {s : St} {xs : Tickets} {k e r n fuel : Nat}

private def put (s : St) (v : Nat) :=
  setReg (store s (s.regs R.requests) v) R.requests (s.regs R.requests + 1)

private theorem appendRequest (a : Live xs k e r s) (saved : s.mem (s.regs R.sp+1) = r)
    (b : Room s n) (space : s.regs R.requests + 1 + n ≤ 2636433) (v : Nat) :
    Live xs k e r (put s v) ∧ (put s v).mem (s.regs R.sp+1) = r ∧ Room (put s v) n := by
  have := a.top; have := b.base
  exact ⟨a.write (.inr ⟨by omega,by omega⟩) (by omega),
    (ite_eq_right (show s.regs R.sp+1 ≠ s.regs R.requests by omega)).trans saved,
    b.low,b.high,Nat.le_succ_of_le b.base,space,b.cap⟩

private theorem request (a : Live xs k e r s) (saved : s.mem (s.regs R.sp+1) = r)
    (b : Room s (credit xs k e r)) (lt : s.regs R.start < s.regs R.stop)
    (hi : s.regs R.stop < 4797152) (space : s.regs R.requests + (s.regs R.stop - s.regs R.start) +
      1 + credit xs k e r ≤ 2636433) (dec : credit xs k e r < fuel) (go : Next fuel) :
    Guard B.request s := by
  induction left : s.regs R.stop - s.regs R.start using Nat.strongRecOn generalizing s with
  | ind left ih =>
    obtain ⟨next,ptr,room⟩ := appendRequest a saved b (by omega) (s.mem (s.regs R.start))
    refine .store (by import_bounds) (.assign (by import_bounds) (.assign (by import_bounds)
      (.branch ⟨trivial,trivial⟩ ?_ ?_)))
    · intro more
      have lt' : s.regs R.start + 1 < s.regs R.stop := of_decide_eq_true more
      have paid : s.regs R.requests + 1 + (s.regs R.stop - (s.regs R.start+1)) +
          1 + credit xs k e r ≤ 2636433 := by omega
      exact ih (s.regs R.stop - (s.regs R.start+1)) (by omega) next ptr room lt' hi paid rfl
    intro _
    have paid : s.regs R.requests + 1 + 1 + credit xs k e r ≤ 2636433 := by omega
    obtain ⟨last,cursor,b'⟩ := appendRequest next ptr room paid 0
    exact .store (by import_bounds) (.assign (by import_bounds) (.jump (resume last cursor b' dec go)))

private theorem missing (a : Live xs k e r s) (saved : s.mem (s.regs R.sp+1) = r)
    (b : Room s (credit xs k e r)) (node : Node (s.regs R.heap) (s.regs R.node))
    (lt : s.regs R.start < s.regs R.stop) (hi : s.regs R.stop < 4797152)
    (space : s.regs R.requests + (s.regs R.stop - s.regs R.start) + 1 + credit xs k e r ≤ 2636433)
    (dec : credit xs k e r < fuel) (go : Next fuel) : Guard B.missing s := by
  have := a.top; have := node.1; have := node.2.1; have := b.cap
  have ne : s.regs R.sp+1 ≠ s.regs R.node+4 := by omega
  exact .store (by import_bounds) (.label (request (a.mark node) ((ite_eq_right ne).trans saved)
    b lt hi space dec go))

theorem lookup (a : Live xs k e r s) (saved : s.mem (s.regs R.sp+1) = r)
    (b : Room s (credit xs k e r + 2)) (node : Node (s.regs R.heap) (s.regs R.node))
    (lt : s.regs R.start < s.regs R.stop) (hi : s.regs R.stop < 4797152)
    (space : s.regs R.requests + (s.regs R.stop - s.regs R.start) + 1 + credit xs k e r ≤ 2636433)
    (dec : credit xs k e r + 2 < fuel) (go : Next fuel) : Guard B.lookup s := by
  have top := a.top; have := node.2.1; have := b.cap; have := b.bound
  have small : Room s (credit xs k e r) := b.cut (by omega)
  have less : credit xs k e r < fuel := by omega
  refine .branch (by import_bounds) (fun _ => cycle _) ?_
  intro first
  refine .branch (by import_bounds) (fun _ => resume a saved small less go) ?_
  intro second
  refine .branch ⟨trivial,trivial⟩ (fun _ => deep b.base (by omega)) ?_
  intro shallow
  refine .branch (by import_bounds) (fun _ => missing a saved small node lt hi space less go) ?_
  intro nz
  have ne : s.regs R.sp ≠ 5128 := of_decide_eq_false shallow
  have even := a.stack.bounds.2
  have raised : s.regs R.sp + 2 ≤ 5128 := by omega
  have charge : weight xs + (k + due r e + 1) + 1 = credit xs k e r + 2 := by unfold credit; omega
  rw [← charge] at b dec
  exact .assign (by import_bounds) (.jump (visit a.db (.push a.stack a.node saved a.text) raised node
    (.inr ⟨of_decide_eq_false first,of_decide_eq_false second⟩) (of_decide_eq_false nz) b dec go))

end FormLang.Stage2.ImportsGuest.Safety
