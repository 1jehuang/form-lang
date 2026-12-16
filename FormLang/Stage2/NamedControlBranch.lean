import FormLang.Stage2.NamedControlLower

/-!
# Exact behavior of one conditional in any surrounding ISA code

Both expressions read the same named state and memory. A comparison writes
only scratch. The direct jump is reached exactly when `Cmp.holds` is true,
even when its destination coincides with the fallthrough. The source cost
counts retired branches, not all rows present in the image. Arithmetic is
`Isa` arithmetic (in particular saturating subtraction, not signed wrap).
-/
namespace FormLang.Stage2.NamedControl
open Isa NamedScalar

variable {n : Nat} {code : List Instr}

def takes (inv : Bool) (v : Nat) : Bool := (v == 0) == inv

def Cmp.diff : Cmp → Nat → Nat → Nat
  | .lt | .ge => fun a b => b - a
  | .gt | .le => fun a b => a - b
  | .eq | .ne => fun a b => (a - b) + (b - a)

theorem Cmp.test_eq (c : Cmp) (a b : Nat) : takes c.invert (c.diff a b) = c.holds a b := by
  apply Bool.eq_iff_iff.mpr
  cases c <;> simp [takes, invert, tag, diff, holds] <;> omega

/-- The two directions of an equality test cannot both contribute. -/
theorem Cmp.diff_bound (c : Cmp) (a b : Nat) : c.diff a b ≤ max a b := by
  cases c <;> simp only [diff] <;> omega

theorem Cmp.calc_correct (c : Cmp) (s : MSt) (tmp a b : Nat)
    (liveA : a < tmp) (liveB : b < tmp) (space : n ≤ tmp) :
    let t := run (c.calc tmp a b) s
    t.regs tmp = c.diff (s.regs a) (s.regs b) ∧ view n t = view n s := by
  constructor
  · cases c <;>
      simp [Cmp.calc, tag, both, run, execB, upd, Nat.ne_of_lt liveA, Nat.ne_of_lt liveB, diff]
  · refine State.ext ?_ (by cases c <;> rfl)
    funext i
    have h₁ : i.val ≠ tmp := by omega
    have h₂ : i.val ≠ tmp + 1 := by omega
    cases c <;> simp [Cmp.calc, tag, both, run, execB, view, upd, h₁, h₂]

private theorem reduced_view {e : Expr n true} {s t : MSt} {j k : Nat}
    (ok : e.Reduced k k s j t) (above : n ≤ k) : view n t = view n s := by
  refine State.ext ?_ ok.memory
  funext i
  exact ok.frame i.val (.inl (by omega)) (.inl (by omega))

/-- No non-aliasing assumption on the two operands or memory reads. -/
theorem Test.operands_correct (a : Test n) (s : MSt) :
    let t := run a.operands s
    t.regs a.left.src = a.lhs.eval (view n s) ∧
    t.regs a.right.src = a.rhs.eval (view n s) ∧ view n t = view n s := by
  have next : a.left.next = n + a.lhs.held := a.lhs.next_eq _ _ _
  have start : n ≤ a.left.next := by omega
  have live : a.left.src < a.left.next := a.lhs.src_lt _ _ (Nat.le_refl n)
  have l : a.lhs.Reduced n n s a.left.src (run a.left.code s) :=
    a.lhs.correct n n 0 s (Nat.le_refl _)
  have r : a.rhs.Reduced a.left.next a.left.next (run a.left.code s) a.right.src
      (run a.right.code (run a.left.code s)) := a.rhs.correct _ _ _ _ start
  have hl := reduced_view l (Nat.le_refl _)
  have combine : run a.operands s = run a.right.code (run a.left.code s) := List.foldl_append
  dsimp only
  rw [combine, r.frame _ (.inl live) (.inl (Nat.ne_of_lt live)), l.value, r.value, hl]
  exact ⟨rfl, rfl, (reduced_view r start).trans hl⟩

theorem Test.live (a : Test n) : n ≤ a.tmp ∧ a.left.src < a.tmp ∧ a.right.src < a.tmp := by
  have l : a.left.next = n + a.lhs.held := a.lhs.next_eq _ _ _
  have r : a.tmp = a.left.next + a.rhs.held := a.rhs.next_eq _ _ _
  have x : a.left.src < a.left.next := a.lhs.src_lt _ _ (Nat.le_refl _)
  exact ⟨by omega, by omega, a.rhs.src_lt _ _ (by omega)⟩

private def charge (bs : List Basic) := bs.foldr (fun b c => bcost b + c) (0 : Cost Res)

private theorem charge_append (xs ys : List Basic) :
    charge (xs ++ ys) = charge xs + charge ys := by
  induction xs with
  | nil => exact (Cost.zero_add _).symm
  | cons b xs ih => exact (congrArg (bcost b + ·) ih).trans (Cost.add_assoc ..).symm

private theorem charge_expr {b} (e : Expr n b) (base dest sp : Nat) :
    charge (e.expand base dest sp).code = e.cost := by
  have single (i : Basic) : charge [i] = bcost i := Cost.add_zero _
  induction e generalizing base dest sp with
  | reg => rfl
  | lit => exact single _
  | load a ih => simp only [Expr.expand, Expr.cost, charge_append, ih, single]; rfl
  | bin x op y ihx ihy =>
    simp only [Expr.expand, Expr.cost, charge_append, ihx, ihy, single]; cases op <;> rfl

private theorem straight (bs : List Basic) (s : MSt) {pc : Int}
    (placement : CodeAt code pc (bs.map Instr.basic)) :
    Steps code pc s (pc + (bs.map Instr.basic).length) (run bs s) (charge bs) := by
  induction bs generalizing pc s with
  | nil => simp only [List.map_nil, List.length_nil, Int.natCast_zero, Int.add_zero]; exact .refl
  | cons b bs ih =>
    change CodeAt code pc ([.basic b] ++ bs.map Instr.basic) at placement
    have first := step_one (st := s) placement.left
    have rest := ih (execB b s) placement.right
    exact (first.trans rest).cast rfl (by simp; omega) rfl

def Test.computeCost (a : Test n) : Cost Res :=
  a.lhs.cost + a.rhs.cost + Isa.mk (if a.cmp.both then 3 else 1) 0 0 0

private theorem charge_test (a : Test n) : charge (a.operands ++ a.arith) = a.computeCost := by
  have cmp (c : Cmp) (k x y : Nat) :
      charge (c.calc k x y) = mk (if c.both then 3 else 1) 0 0 0 := by
    apply Cost.ext; funext r; cases c <;> cases r <;> rfl
  rw [charge_append, Test.operands, charge_append, Test.arith, cmp,
    show charge a.left.code = a.lhs.cost from charge_expr a.lhs _ _ _,
    show charge a.right.code = a.rhs.cost from charge_expr a.rhs _ _ _]
  rfl

private theorem compute (a : Test n) (s : MSt) {pc : Int}
    (placement : CodeAt code pc ((a.operands ++ a.arith).map Instr.basic)) :
    ∃ t, Steps code pc s (pc + ((a.operands ++ a.arith).map Instr.basic).length) t a.computeCost ∧
      takes a.cmp.invert (t.regs a.tmp) = a.holds (view n s) ∧ view n t = view n s := by
  obtain ⟨start, liveA, liveB⟩ := a.live
  obtain ⟨left, right, frame⟩ := a.operands_correct s
  have ar := a.cmp.calc_correct (run a.operands s) _ _ _ liveA liveB start
  have path := straight _ s placement
  rw [charge_test, show run (a.operands ++ a.arith) s = run a.arith (run a.operands s)
    from List.foldl_append] at path
  refine ⟨_, path, ?_, ar.2.trans frame⟩
  rw [Test.arith, ar.1, left, right, Cmp.test_eq]; rfl

def gateCost (inv hit : Bool) : Cost Res := if inv || hit then brC + brC else brC

theorem edge_run {pc : Int} {k dest : Nat} (s : MSt) (placement : CodeAt code pc [edge k dest])
    (here : pc = k) : Steps code pc s dest s brC := by
  have step := step_one (st := s) placement
  simp only [edge, stepI] at step
  exact step.cast rfl (by omega) rfl

/-- An inverted test consumes two branch instructions regardless of the
result. A non-inverted miss skips the direct jump, costing just one. -/
theorem gate_correct {k dest tmp : Nat} {inv : Bool} (s : MSt)
    (placement : CodeAt code k (gate inv tmp ++ [edge (k + (gate inv tmp).length) dest])) :
    let hit := takes inv (s.regs tmp)
    Steps code k s (↑(if hit then dest else k + (gate inv tmp).length + 1) : Int) s
      (gateCost inv hit) := by
  have jump := edge_run s placement.right (Int.natCast_add ..).symm
  cases inv with
  | false =>
    have bz := step_one (st := s) (show CodeAt code k [.bz tmp 2] from placement.left)
    by_cases zero : s.regs tmp = 0
    · simp [takes, zero, gateCost, gate]; simp [stepI, zero] at bz
      exact bz.cast rfl (by omega) rfl
    · simp [takes, zero, gateCost]; simp [stepI, zero] at bz
      exact bz.trans jump
  | true =>
    have gates : CodeAt code k ([.bz tmp 2] ++ [.jmp 2]) := placement.left
    have bz := step_one (st := s) gates.left
    by_cases zero : s.regs tmp = 0
    · simp [takes, zero, gateCost]; simp [stepI, zero] at bz
      exact bz.trans jump
    · simp [takes, zero, gateCost, gate]; simp [stepI, zero] at bz
      have skip := step_one (st := s) gates.right
      simp only [stepI] at skip
      exact (bz.trans skip).cast rfl (by simp; omega) rfl

def Test.cost (a : Test n) (hit : Bool) := a.computeCost + gateCost a.cmp.invert hit

theorem Test.correct (a : Test n) {k dest : Nat} (s : MSt)
    (placement : CodeAt code k (a.fixed ++ [edge (k + a.fixed.length) dest])) :
    let hit := a.holds (view n s)
    ∃ t, Steps code k s (↑(if hit then dest else k + a.fixed.length + 1) : Int) t (a.cost hit) ∧
      view n t = view n s := by
  rw [Test.fixed, List.length_append, ← Nat.add_assoc, List.append_assoc] at placement
  obtain ⟨mid, first, test, frame⟩ := compute a s placement.left
  have tail := placement.right
  rw [← Int.natCast_add] at tail
  have last := gate_correct mid tail
  dsimp only at last ⊢
  rw [test] at last
  rw [Test.fixed, List.length_append, ← Nat.add_assoc]
  exact ⟨mid, first.trans (last.cast (Int.natCast_add ..) rfl rfl), frame⟩

end FormLang.Stage2.NamedControl
