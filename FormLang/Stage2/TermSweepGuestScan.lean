import FormLang.Stage2.TermGuestCuts

/-!
# Sweeping the named program: shared loop and charge rules

Each ascending scan is a do-while loop. The prefix invariant is stated at
its real control cursor, including the fallthrough on the last turn. A
successful guarded fold supplies all intermediate checks, not just the
last output. No control path or successful transition is an input to the
final collector theorem.
-/
namespace FormLang.Stage2.TermGuest.Sweep
open NamedControl TermMemo TermCompact

variable {s t u : St} {n i : Nat} {head exit : Cursor}

/-- Registers untouched from `unmark` through the jump to `cold`. -/
structure Frame (s t : St) : Prop extends Saved s t where
  fuel : t.regs R.fuel = s.regs R.fuel
  sub : t.regs R.sub = s.regs R.sub
  cut : t.regs R.cut = s.regs R.cut
  lift : t.regs R.lift = s.regs R.lift

/-- Each field is checked by reduction against the concrete post-state. -/
scoped notation "sweepFrame%" => Frame.mk (Saved.mk rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl

theorem Frame.refl : Frame s s := sweepFrame%

theorem Frame.trans (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨⟨b.pc.trans a.pc, b.stop.trans a.stop, b.sp.trans a.sp, b.floor.trans a.floor,
    b.ctx.trans a.ctx, b.globals.trans a.globals, b.k.trans a.k⟩,
    b.fuel.trans a.fuel, b.sub.trans a.sub, b.cut.trans a.cut, b.lift.trans a.lift⟩

theorem addr_next (i) : addr i + 6 = addr (i+1) := by unfold addr; omega

theorem root_next (i) : root i + 1 = root (i+1) := rfl

/-- The final branch of a turn either jumps back to the loop's label or
falls through to the actual next command. -/
theorem test {l : Label} {a : Test 21} (h : (a.holds s = true) ↔ i < n) :
    Run (.branch a l.bytes :: exit) s (if i < n then l.cursor else exit) s := by
  split
  · exact .yes (h.mpr ‹_›) .refl
  · exact .no (Bool.eq_false_iff.mpr (mt h.mp ‹_›)) .refl

theorem scanOption {α : Type} {x y : α} (f : Nat → Option α) (turn : Nat → α → Option α)
    (I : Nat → α → St → Prop) (pos : 0 < n) (init : f 0 = some x) (start : I 0 x s)
    (eq : ∀ i, f (i+1) = (f i).bind (turn i)) (done : f n = some y)
    (body : ∀ i u a b, i < n → I i a u → turn i a = some b →
      ∃ v, Run head u (if i+1 < n then head else exit) v ∧ I (i+1) b v) :
    ∃ t, Run head s exit t ∧ I n y t := by
  have prefix_run (j : Nat) (b : α) (le : j ≤ n) (result : f j = some b) :
      ∃ t, Run head s (if j < n then head else exit) t ∧ I j b t := by
    induction j generalizing b with
    | zero =>
      rw [init, Option.some.injEq] at result
      rw [ite_eq_left pos, ← result]
      exact ⟨s,.refl,start⟩
    | succ j ih =>
      rw [eq] at result
      obtain ⟨a,prev,step⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨u,path,inv⟩ := ih _ (Nat.le_of_lt le) prev
      rw [ite_eq_left (show j < n from le)] at path
      obtain ⟨v,next,post⟩ := body j u a b le inv step
      exact ⟨v,path.trans next,post⟩
  simpa only [ite_eq_right (Nat.lt_irrefl n)] using prefix_run n y (Nat.le_refl _) done

theorem scan (I : Nat → St → Prop) (pos : 0 < n) (start : I 0 s)
    (body : ∀ i u, i < n → I i u →
      ∃ v, Run head u (if i+1 < n then head else exit) v ∧ I (i+1) v) :
    ∃ t, Run head s exit t ∧ I n t :=
  scanOption (fun _ => some ()) (fun _ _ => some ()) (fun i _ => I i) pos rfl start
    (fun _ => rfl) rfl (fun i u _ _ hi inv _ => body i u hi inv)

theorem charge_eq (heap : s.regs R.heap = addr n) : s.regs R.heap - 2600000 = 6*n :=
  (congrArg (· - 2600000) heap).trans (Nat.add_sub_cancel_left 2600000 (6*n))

open NamedScalar in
private theorem sub_lit (s : St) (r : Fin 21) (k : Fin (2^64)) :
    (Expr.bin (.reg r) .sub (.lit k)).eval s = s.regs r - k.val := rfl

/-- The rejected edge has only changed `p`. In particular, even the old
bucket heads, memo words and links are still intact. -/
theorem unpaid (heap : s.regs R.heap = addr n) (low : s.regs R.fuel < 6*n) :
    Run B.sweep s B.reject (setReg s R.p (6*n)) := by
  refine .assign ?_
  rw [sub_lit, show (2600000 : Fin (2^64)).val = 2600000 from rfl, charge_eq heap]
  exact .yes (decide_eq_true low) .refl

/-- The charged register depends on the *old* arena size, not the count of
live rows. No other guard or write occurs on the way to `unmark`. -/
theorem paid (heap : s.regs R.heap = addr n) (enough : 6*n ≤ s.regs R.fuel) :
    Run B.sweep s B.unmark
      (setReg (setReg (setReg s R.p (6*n)) R.fuel (s.regs R.fuel - 6*n)) R.node 2600000) := by
  refine .assign ?_
  rw [sub_lit, show (2600000 : Fin (2^64)).val = 2600000 from rfl, charge_eq heap]
  exact .no (decide_eq_false (Nat.not_lt_of_ge enough)) (.assign (.assign (.label .refl)))

end FormLang.Stage2.TermGuest.Sweep
