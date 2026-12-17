import FormLang.Stage2.RegisterGuestSafeExprFrame

/-!
# Guard the expression writers

The only same-token cycle is `combine` through `write_slot` back to
`combine`. It clears the current operator first, so the second visit is
guaranteed to dispatch to `first`. All other recursive continuations use
the next tape position.
-/
namespace FormLang.Stage2.RegisterGuest.Safety.Body.ExprSafety
open ExprExec (calcState)

variable {heap stop base mode d p : Nat} {s : St}

structure Ready (heap stop base mode p : Nat) : Prop where
  atom : ∀ {s d}, Live heap stop base mode d s → s.regs R.p = p → Guard B.atom s
  combine : ∀ {s d}, Live heap stop base mode d s → s.regs R.p = p →
    Budget (s.regs R.pc) d (s.regs R.op) → Guard B.combine s

/-- Each of the four selector tests may transfer to the same slot writer.
The fallback writes the target register and goes straight to `next_line`.
Neither arm assumes that the selector or its lookahead has a particular value. -/
private theorem writeValue (next : Next heap stop base) (h : Live heap stop base mode d s)
    (small : s.regs R.pc ≤ 75700) (safe : s.mem (s.regs R.pc) ≠ 7)
    (resume : Live heap stop base mode d (publish s (s.regs R.item)) →
      Guard B.combine (publish s (s.regs R.item))) : Guard B.write_value s := by
  have slot : Guard B.write_slot s := by
    refine .store (by reg_bounds) (.assign (by reg_bounds) (.jump (l := .combine) ?_))
    exact resume (h.publishRow _ small safe)
  have := h.frame.pBound
  iterate 3 refine .branch (l := .write_slot) ⟨trivial,trivial⟩ (fun _ => slot) (fun _ => ?_)
  refine .branch (l := .write_slot) (by reg_bounds) (fun _ => slot) (fun _ => ?_)
  refine .store (by reg_bounds) (.assign (by reg_bounds) (.jump (l := .next_line) ?_))
  refine next (h.publishRow (s.regs R.target) small safe).frame ?_
  change s.regs R.pc + 4 ≤ 75800
  omega

/-- The numeral payload is read after the opcode store. Its value may
fill a whole machine word, but it is not used as an address or addend. -/
theorem constantGuard (next : Next heap stop base) (here : Ready heap stop base mode p)
    (h : Live heap stop base mode d s) (pos : s.regs R.p = p) (room : s.regs R.pc < 75536) :
    Guard B.constant s := by
  refine .check ⟨trivial,trivial⟩ ?_
  intro pass
  have tmp : s.regs R.tmp < 27 := Nat.lt_of_not_ge (of_decide_eq_false pass)
  have := h.frame.pBound
  refine .assign trivial (.assign (by reg_bounds) ?_)
  iterate 3 refine .store (by reg_bounds) ?_
  refine .jump (l := .write_value) ?_
  let u := setReg (setReg s R.item (s.regs R.tmp)) R.tmp (s.regs R.tmp+1)
  let x := (store s (s.regs R.pc) 0).mem (s.regs R.p-1)
  have live : Live heap stop base mode d u := ⟨h.frame,h.stack,h.start,h.modeEq,h.opcode⟩
  have small : s.regs R.pc ≤ 75700 := by omega
  refine writeValue next (live.stageRow 0 x 0 small) small (stage_ne u (code := 0) x 0 (by decide)) ?_
  exact fun out => here.combine out pos (Budget.literal room h.stack.cap)

private theorem popGuard (next : Next heap stop base) (here : Ready heap stop base mode p)
    (h : Live heap stop base mode (d+1) s) (pos : s.regs R.p = p)
    (room : s.regs R.pc + 8*(d+1) ≤ 75700) (safe : s.mem (s.regs R.pc) ≠ 7) :
    Guard B.pop s := by
  have := h.stack.bound
  iterate 4 refine .assign (by reg_bounds) ?_
  have small : s.regs R.pc ≤ 75700 := by omega
  refine .label (writeValue next h.popped small safe ?_)
  exact fun out => here.combine out pos (Budget.load room)

/-- Once `]` is observed the tape has another cell. The staged load
cannot overwrite a saved opcode, so `pop` can restore it unchanged. -/
theorem closeGuard (next : Next heap stop base) (h : Live heap stop base mode (d+1) s)
    (room : s.regs R.pc + 8*(d+1) ≤ 75700)
    (later : s.regs R.p + 3 ≤ stop → Ready heap stop base mode (s.regs R.p+3)) :
    Guard B.close s := by
  have := h.frame.pBound
  refine .check (by reg_bounds) ?_
  intro close
  have right : s.mem (s.regs R.p) = 93 := Decidable.of_not_not (of_decide_eq_false close)
  have nz : s.mem (s.regs R.p) ≠ 0 := by omega
  have after := h.step nz
  refine .assign (by reg_bounds) (.check ⟨trivial,trivial⟩ ?_)
  intro pass
  have dst : s.regs R.dst < 27 := Nat.lt_of_not_ge (of_decide_eq_false pass)
  refine .assign trivial (.assign (by reg_bounds) ?_)
  iterate 3 refine .store (by reg_bounds) ?_
  let u := setReg (setReg (setReg s R.p (s.regs R.p+3)) R.item (s.regs R.dst)) R.tmp (s.regs R.dst+1)
  have live : Live heap stop base mode (d+1) u := ⟨after.frame,h.stack,h.start,h.modeEq,h.opcode⟩
  have small : s.regs R.pc ≤ 75700 := by omega
  exact popGuard next (later (h.frame.more nz)) (live.stageRow 3 (s.regs R.left) 0 small)
    rfl room (stage_ne u (code := 3) (s.regs R.left) 0 (by decide))

/-- A pending operation can produce only opcode one or two. Its slot
writer resets `op` to zero and discharges one row of the local debt. -/
theorem combineGuard (next : Next heap stop base) (h : Live heap stop base mode d s)
    (room : Budget (s.regs R.pc) d (s.regs R.op))
    (first : ∀ {t}, Live heap stop base mode d t → t.regs R.p = s.regs R.p →
      t.regs R.pc + 8*d ≤ 75700 → Guard B.first t) : Guard B.combine s := by
  refine .branch (l := .first) ⟨trivial,trivial⟩ (fun _ => first h rfl room.low) ?_
  intro miss
  have pending : s.regs R.op ≠ 0 := of_decide_eq_false miss
  have safe : s.regs R.op ≠ 7 := by have := h.opcode; omega
  have small : s.regs R.pc ≤ 75700 := by have := room.low; omega
  refine .check ⟨trivial,trivial⟩ ?_
  intro pass
  have dst : s.regs R.dst < 27 := Nat.lt_of_not_ge (of_decide_eq_false pass)
  refine .assign (by reg_bounds) ?_
  iterate 3 refine .store (by reg_bounds) ?_
  refine .assign trivial (.assign trivial (.jump (l := .write_value) ?_))
  have live : Live heap stop base mode d (calcState s) :=
    ⟨h.frame,h.stack,h.start,h.modeEq,Nat.zero_le _⟩
  refine writeValue next (live.stageRow (s.regs R.op) (s.regs R.left) (s.regs R.item) small) small
    (stage_ne (calcState s) _ _ safe) ?_
  intro out
  exact .yes (l := .first) ⟨trivial,trivial⟩ rfl (first out rfl (room.fold pending).low)

end FormLang.Stage2.RegisterGuest.Safety.Body.ExprSafety
