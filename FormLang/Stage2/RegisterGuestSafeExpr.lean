import FormLang.Stage2.RegisterGuestSafeExprWrite

/-!
# Safety at the register assembler's `expression` entry

Induct on the distance to the tape sentinel, not on a successful parse.
`atom` advances the cursor even when reading the sentinel. Its branches
only dereference the advanced cursor after a nonzero tag has established
that it is still on the tape. Each operator and each close consumes a
nonzero tag too. The two exits resume the statement's own guards.
-/
namespace FormLang.Stage2.RegisterGuest.Safety.Body
namespace ExprSafety
open ExprExec (init read minus)

variable {heap stop base mode d p : Nat} {s : St}

theorem beginGuard (go : Guard B.atom (init s)) : Guard B.begin_expr s :=
  .assign trivial (.assign trivial (.assign trivial (.label go)))

private theorem openGuard (here : Ready heap stop base mode p) (h : Live heap stop base mode d s)
    (pos : s.regs R.p = p) : Guard B.open s := by
  refine .check ⟨trivial,trivial⟩ ?_
  intro ok
  have space : s.regs R.sp < 5248 := Nat.lt_of_not_ge (of_decide_eq_false ok)
  have after := h.pushed space
  have live : Live heap stop base mode (d+1) (init (push s)) :=
    ⟨after.frame,after.stack,h.start,h.modeEq,Nat.zero_le _⟩
  iterate 3 refine .store (by reg_bounds) ?_
  exact .assign (by reg_bounds) (.jump (l := .begin_expr) (beginGuard (here.atom live pos)))

private theorem registerGuard (here : Ready heap stop base mode p)
    (h : Live heap stop base mode d s) (pos : s.regs R.p = p) (room : s.regs R.pc < 75536)
    (node : Node heap (s.regs R.item)) : Guard (B.atom.drop 6) s := by
  have := node.2.1
  have := h.frame.tape.heap_hi
  iterate 2 refine .skip (by reg_bounds) ?_
  refine .assign (by reg_bounds) (.jump (l := .combine) ?_)
  have budget : Budget (s.regs R.pc) d (s.regs R.op) := by
    have := h.stack.cap
    unfold Budget
    split <;> omega
  exact here.combine (d := d) ⟨h.frame,h.stack,h.start,h.modeEq,h.opcode⟩ pos budget

private theorem atomGuard (next : Next heap stop base) (h : Live heap stop base mode d s)
    (later : s.regs R.p + 3 ≤ stop → Ready heap stop base mode (s.regs R.p+3)) :
    Guard B.atom s := by
  have := h.frame.pBound
  have after (nz : s.mem (s.regs R.p) ≠ 0) : Live heap stop base mode d (read s) :=
    ⟨(h.step nz).frame,h.stack,h.start,h.modeEq,h.opcode⟩
  refine .check ⟨trivial,trivial⟩ ?_
  intro ok
  have room : s.regs R.pc < 75536 := Nat.lt_of_not_ge (of_decide_eq_false ok)
  refine .assign (by reg_bounds) (.assign (by reg_bounds) ?_)
  refine .branch (l := .open) ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro hit
    have tag : s.mem (s.regs R.p) = 91 := of_decide_eq_true hit
    have nz : s.mem (s.regs R.p) ≠ 0 := by omega
    exact openGuard (later (h.frame.more nz)) (after nz) rfl
  refine .branch (l := .constant) ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro hit
    have tag : s.mem (s.regs R.p) = 1 := of_decide_eq_true hit
    have nz : s.mem (s.regs R.p) ≠ 0 := by omega
    exact constantGuard next (later (h.frame.more nz)) (after nz) rfl room
  refine .check ⟨trivial,trivial⟩ ?_
  intro pass
  have high : 2000000 ≤ s.mem (s.regs R.p) := Nat.le_of_not_lt (of_decide_eq_false pass)
  have nz : s.mem (s.regs R.p) ≠ 0 := by omega
  exact registerGuard (later (h.frame.more nz)) (after nz) rfl room (h.frame.node high)

private theorem operatorGuard (h : Live heap stop base mode d s) (nz : s.mem (s.regs R.p) ≠ 0)
    (later : s.regs R.p + 3 ≤ stop → Ready heap stop base mode (s.regs R.p+3)) :
    Guard B.operator s := by
  have := h.frame.pBound
  exact .assign (by reg_bounds) (.jump (l := .atom) ((later (h.frame.more nz)).atom (h.step nz) rfl))

private theorem firstGuard (next : Next heap stop base) (result : ResultCut heap stop base mode)
    (h : Live heap stop base mode d s) (room : s.regs R.pc + 8*d ≤ 75700)
    (later : s.regs R.p + 3 ≤ stop → Ready heap stop base mode (s.regs R.p+3)) :
    Guard B.first s := by
  have := h.frame.pBound
  let plus := setReg (setReg s R.left (s.regs R.item)) R.op 1
  have add : Live heap stop base mode d plus :=
    ⟨h.frame,h.stack,h.start,h.modeEq,show 1 ≤ 2 by decide⟩
  have sub : Live heap stop base mode d (minus s) :=
    ⟨h.frame,h.stack,h.start,h.modeEq,Nat.le_refl 2⟩
  refine .assign trivial (.assign trivial (.branch (l := .operator) (by reg_bounds) ?_ (fun _ => ?_)))
  · intro hit
    have tok : s.mem (s.regs R.p) = 43 := of_decide_eq_true hit
    exact operatorGuard add (show s.mem (s.regs R.p) ≠ 0 by omega) later
  refine .assign trivial (.branch (l := .operator) (by reg_bounds) ?_ (fun _ => ?_))
  · intro hit
    have tok : s.mem (s.regs R.p) = 45 := of_decide_eq_true hit
    exact operatorGuard sub (show s.mem (s.regs R.p) ≠ 0 by omega) later
  refine .branch (l := .result) ⟨trivial,trivial⟩ ?_ ?_
  · intro _
    exact result sub.frame (show s.regs R.pc ≤ 75700 by omega) h.start h.modeEq
  · intro inner
    have nonempty : s.regs R.sp ≠ 5200 := of_decide_eq_false inner
    cases d with
    | zero => exact False.elim (nonempty h.stack.top)
    | succ d => exact closeGuard next sub room later

/-- At a fixed position a fold may revisit `combine` once with no
pending operator. Every other cycle consumes at least one tape token. -/
theorem ready (next : Next heap stop base) (result : ResultCut heap stop base mode) (p : Nat) :
    Ready heap stop base mode p := by
  induction fuel : stop - p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have later (more : p+3 ≤ stop) : Ready heap stop base mode (p+3) :=
      ih (stop - (p+3)) (by omega) (p+3) rfl
    constructor
    · intro s d h pos
      exact atomGuard next h (pos ▸ later)
    · intro s d h pos room
      refine combineGuard next h room ?_
      intro t live same budget
      apply firstGuard next result live budget
      rw [same,pos]
      exact later

end ExprSafety

/-- The expression entry requires no initial code-space bound: `atom`
checks the frontier before reading its first token. -/
theorem expression {heap stop base mode : Nat} (next : Next heap stop base)
    (result : ResultCut heap stop base mode) : ExprCut heap stop base mode := by
  intro s h modeEq
  let t := setReg (setReg s R.start (s.regs R.p)) R.sp 5200
  have live : ExprSafety.Live heap stop base mode 0 (ExprExec.init t) :=
    ⟨h,⟨rfl,by decide,fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩,
      Nat.le_of_lt h.pBound,modeEq,Nat.zero_le _⟩
  refine .assign trivial (.assign trivial (.label (ExprSafety.beginGuard ?_)))
  exact (ExprSafety.ready next result (s.regs R.p)).atom live rfl

end FormLang.Stage2.RegisterGuest.Safety.Body
