import FormLang.Stage2.SimdGuestSafetyRules

/-! Backwards safety through publication and the two final loops. A record
adds four output words. This gives the alignment needed at `branch` and
leaves the payload copy disjoint from the upper guest half. -/
namespace FormLang.Stage2.SimdGuest.Safety
open NamedScalar (Expr Op)
open NamedControl (Test Cmp)

/-- Normalize only a local source expression or test, not the listing or
its lowering. The remaining obligations are linear arithmetic. -/
scoped macro "simd_bounds" : tactic => `(tactic| (
  simp (config := { decide := true }) only [Bounded, Expr.eval, Op.eval, Test.holds,
    Cmp.holds, setReg, SimdGuest.store, LinuxSeed.guestWords, Fin.val_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.add_eq, Nat.sub_eq, true_and, and_true,
    decide_eq_true_eq, decide_eq_false_iff_not, ite_true, ite_false] <;> omega))

variable {s : St}

private theorem publish : Guard B.publish s :=
  .store (by simd_bounds) (.store (by simd_bounds) (.label .halt))

private theorem copy {s : St} (le : s.regs R.body ≤ s.regs R.end)
    (stop : s.regs R.end ≤ 8900000)
    (space : s.regs R.limit + (s.regs R.end - s.regs R.body) ≤ 9500000) : Guard B.copy s := by
  let t := setReg (setReg (store s (s.regs R.limit) (s.mem (s.regs R.body)))
    R.limit (s.regs R.limit + 1)) R.body (s.regs R.body + 1)
  refine .skip (by simd_bounds) (.store (by simd_bounds) (.assign (by simd_bounds)
    (.assign (by simd_bounds) (.branch (l := .copy) ⟨trivial,trivial⟩ ?_ (fun _ => publish)))))
  intro hit
  have more : s.regs R.body + 1 ≤ s.regs R.end := of_decide_eq_true hit
  apply copy (s := t) more stop
  change s.regs R.limit + 1 + (s.regs R.end - (s.regs R.body + 1)) ≤ 9500000
  omega
termination_by s.regs R.end - s.regs R.body
decreasing_by
  change s.regs R.end - (s.regs R.body + 1) < _
  omega

variable {left : Nat}

private def Scan (left : Nat) (s : St) :=
  s.regs R.j + 4 * left = s.regs R.out ∧ s.regs R.i ≤ s.regs R.j ∧
  s.regs R.out ≤ 9065536 ∧ s.regs R.pc ≤ 16384 ∧
  s.regs R.body ≤ s.regs R.end ∧ s.regs R.end ≤ 8900000 ∧
  s.regs R.end ≤ s.regs R.body + 241664

private def Next (left : Nat) := ∀ {s}, Scan left s → Guard B.next s

private theorem resolve (h : Scan left s) (next : Next left) : Guard B.resolve s := by
  have ⟨pos,_,out,pc,_⟩ := h
  refine .skip ⟨trivial,trivial⟩ (.check ⟨trivial,trivial⟩ ?_)
  intro hit
  have small : ¬ s.regs R.k > s.regs R.pc := of_decide_eq_false hit
  refine .assign (by simd_bounds) (.skip ⟨trivial,trivial⟩ (.assign ⟨trivial,trivial⟩
    (.branch (l := .forward) (by simd_bounds) ?_
      (fun _ => .branch (l := .back) (by simd_bounds) ?_ ?_))))
  · exact fun _ => .skip ⟨trivial,trivial⟩ (.store (by simd_bounds) (.label (next h)))
  · exact fun _ => .skip ⟨trivial,trivial⟩ (.store (by simd_bounds) (.jump (l := .next) (next h)))
  · exact fun _ => .skip ⟨trivial,trivial⟩ (.store (by simd_bounds) (.jump (l := .next) (next h)))

private theorem payload (h : Scan left s) : Guard B.payload s := by
  have ⟨_,_,out,_,body,stop,space⟩ := h
  refine .assign trivial (.label (copy body stop ?_))
  change s.regs R.out + (s.regs R.end - s.regs R.body) ≤ 9500000
  omega

private theorem branch_body (h : Scan left s) (next : Next left) : Guard B.branch s := by
  have ⟨pos,_,out,_⟩ := h
  refine .branch (l := .payload) ⟨trivial,trivial⟩ (fun _ => payload h) (fun _ =>
    .branch (l := .conditional) (by simd_bounds) ?_ (fun _ =>
      .branch (l := .next) (by simd_bounds) (fun _ => next h) ?_))
  · exact fun _ => .assign (by simd_bounds) (.label (resolve h next))
  · exact fun _ => .assign (by simd_bounds) (.jump (l := .resolve) (resolve h next))

private theorem branches (h : Scan left s) : Guard B.branch s := by
  induction left generalizing s with
  | zero =>
    refine .branch (l := .payload) ⟨trivial,trivial⟩ (fun _ => payload h) ?_
    intro miss
    exact (of_decide_eq_false (p := s.regs R.j = s.regs R.out) miss h.1).elim
  | succ left ih =>
    apply branch_body h
    intro t scan
    obtain ⟨pos,idx,out,pc,body,stop,space⟩ := scan
    refine .assign (by simd_bounds) (.assign (by simd_bounds)
      (.jump (l := .branch) (ih ⟨?_,?_,out,pc,body,stop,space⟩)))
    · change t.regs R.j + 4 + 4 * left = t.regs R.out
      omega
    · change t.regs R.i + 1 ≤ t.regs R.j + 4
      omega

theorem finish (out : s.regs R.out = 9000000 + 4 * s.regs R.row) (row : s.regs R.row ≤ 16384)
    (pc : s.regs R.pc ≤ 16384) (body : s.regs R.body ≤ s.regs R.end)
    (stop : s.regs R.end ≤ 8900000) (space : s.regs R.end ≤ s.regs R.body + 241664) :
    Guard B.finish s := by
  refine .skip ⟨trivial,trivial⟩ (.skip ⟨trivial,trivial⟩ (.skip ⟨trivial,trivial⟩
    (.assign trivial (.assign trivial (.label (branches (left := s.regs R.row)
      ⟨out.symm,?_,?_,pc,body,stop,space⟩))))))
  · exact Nat.zero_le _
  · change s.regs R.out ≤ 9065536
    omega

end FormLang.Stage2.SimdGuest.Safety
