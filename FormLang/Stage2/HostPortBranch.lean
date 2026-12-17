import FormLang.Stage2.HostPortExpr

/-!
# Control rows cannot silently dispatch

Use the original proof for the gate and symbolic edge. Every retired row
of that suffix is a branch. For the comparison's own synthesized ADD the
sum is just the absolute difference of two words, hence fits.
-/
namespace FormLang.Stage2.HostPort
open Isa (MSt Instr Basic execB upd CodeAt)
open NamedScalar (run view)
open NamedControl (Cmd Test Cmp takes gate edge gateCost)
open Backend.Rv64 (Safe)

variable {n : Nat} {checked : Bool} {s : MSt} {code : List Instr} {pc dst : Int}

private theorem diff_ok {x y k : Nat} (a : x < k) (b : y < k)
    (fit : s.regs x - s.regs y + (s.regs y - s.regs x) < 2^64) :
    Straight checked [.sub k x y, .sub (k+1) y x, .add k k (k+1)] s := by
  refine ⟨⟨trivial,fun _ => trivial⟩,⟨trivial,fun _ => trivial⟩,⟨trivial,fun _ => ?_⟩,trivial⟩
  simp only [Safe, execB, upd, Nat.ne_of_lt a, Nat.ne_of_lt b, Nat.ne_of_lt (Nat.lt_succ_self k),
    ite_false, ite_true]
  exact fit

private theorem calc_ok {x y k : Nat} (cmp : Cmp) (a : x < k) (b : y < k)
    (fit : checked = true → cmp.diff (s.regs x) (s.regs y) < 2^64) :
    Straight checked (cmp.calc k x y) s := by
  have simple (p q : Nat) : Straight checked [.sub k p q] s :=
    ⟨⟨trivial,fun _ => trivial⟩,trivial⟩
  have both (h : checked = true → s.regs x - s.regs y + (s.regs y - s.regs x) < 2^64) :
      Straight checked [.sub k x y, .sub (k+1) y x, .add k k (k+1)] s := by
    cases checked with
    | false => exact ⟨⟨trivial,by simp⟩,⟨trivial,by simp⟩,⟨trivial,by simp⟩,trivial⟩
    | true => exact diff_ok a b (h rfl)
  cases cmp with
  | eq | ne => exact both fit
  | lt | ge => exact simple y x
  | le | gt => exact simple x y

private theorem branch_bound {t : MSt} {c : Cost Isa.Res} (run : Isa.Steps code pc s dst t c) :
    c.get .branch ≤ c.get .instr := by
  induction run with
  | refl => exact Nat.le_refl _
  | @step p u i j v d _ _ k _ st _ ih =>
    have cost : (Isa.stepI i p u).2.2 = d := congrArg (fun r => r.2.2) st
    have bound : d.get .branch ≤ d.get .instr := by
      rw [← cost]; cases i with
      | basic b => cases b <;> exact Nat.zero_le _
      | bz | jmp => exact Nat.le_refl _
    rw [Cost.add_get,Cost.add_get]; omega

private theorem branches {t : MSt} {c : Cost Isa.Res} (run : Isa.Steps code pc s dst t c)
    (all : c.get .instr ≤ c.get .branch) : Trace checked code pc s dst t [] := by
  induction run with
  | refl => exact .refl
  | @step p u i j v d _ _ k f st tail ih =>
    have cost : (Isa.stepI i p u).2.2 = d := congrArg (fun r => r.2.2) st
    have a : d.get .instr = 1 := by
      rw [← cost]; cases i with
      | basic b => cases b <;> rfl
      | bz | jmp => rfl
    have le := branch_bound tail
    rw [Cost.add_get,Cost.add_get] at all
    have nz : d.get .branch ≠ 0 := by omega
    have eq : d.get .branch = 1 ∧ Ordinary checked i u := by
      rw [← cost] at nz ⊢
      cases i with
      | basic b => cases b <;> exact (nz rfl).elim
      | bz | jmp => exact ⟨rfl,trivial,fun _ => trivial⟩
    refine .step f eq.2 ?_
    rw [st]
    exact ih (by omega)

theorem edge_run {k dest : Nat} (placed : CodeAt code k [edge k dest]) :
    Trace checked code k s dest s [] :=
  branches (NamedControl.edge_run s placed rfl) (Nat.le_refl _)

private theorem gate_run {k dest tmp : Nat} {inv : Bool} (s : MSt)
    (placed : CodeAt code k (gate inv tmp ++ [edge (k + (gate inv tmp).length) dest])) :
    Trace checked code k s (↑(if takes inv (s.regs tmp) then dest else k + (gate inv tmp).length + 1) : Int) s [] := by
  apply branches (NamedControl.gate_correct s placed)
  unfold gateCost
  split <;> exact Nat.le_refl _

/-- The original comparison arithmetic and source predicate, with dynamic
safety derived for all operands and no emitted events on either edge. -/
theorem test_run (a : Test n) {k dest : Nat}
    (placed : CodeAt code k (a.fixed ++ [edge (k + a.fixed.length) dest]))
    (ok : checked = true → SafeExpr a.lhs (view n s) ∧ SafeExpr a.rhs (view n s))
    (fits : checked = true → Fits (view n s)) :
    ∃ t, Trace checked code k s
      (↑(if a.holds (view n s) then dest else k + a.fixed.length + 1) : Int) t [] ∧
      view n t = view n s := by
  obtain ⟨start,liveA,liveB⟩ := a.live
  obtain ⟨left,right,frame⟩ := a.operands_correct s
  have ar := a.cmp.calc_correct (run a.operands s) _ _ _ liveA liveB start
  have bound : checked = true → a.cmp.diff ((run a.operands s).regs a.left.src)
      ((run a.operands s).regs a.right.src) < 2^64 := by
    intro yes
    rw [left,right]
    apply Nat.lt_of_le_of_lt (Cmp.diff_bound ..)
    exact Nat.max_lt.mpr ⟨(fits yes).eval _ (ok yes).1, (fits yes).eval _ (ok yes).2⟩
  have safe : Straight checked (a.operands ++ a.arith) s :=
    (straight_operands a ok).append (calc_ok _ liveA liveB bound)
  rw [Test.fixed,List.length_append,← Nat.add_assoc,List.append_assoc] at placed
  have first := safe.trace placed.left
  rw [show run (a.operands ++ a.arith) s = run a.arith (run a.operands s) from List.foldl_append] at first
  have tail := placed.right
  rw [← Int.natCast_add] at tail
  have last := gate_run (checked := checked) (run a.arith (run a.operands s)) tail
  rw [Test.arith,ar.1,left,right,Cmp.test_eq] at last
  rw [Test.fixed,List.length_append,← Nat.add_assoc]
  exact ⟨_,first.trans (last.cast (Int.natCast_add ..) rfl),ar.2.trans frame⟩

end FormLang.Stage2.HostPort
