import FormLang.Stage2.RegisterGuestPassNames

/-! Run the identical guard sequences at `register_list` and `vector_list`.
    The two store sequences differ: the scalar counter is incremented
    before storing, the vector counter afterwards. -/
namespace FormLang.Stage2.RegisterGuest.Pass

def start (vec : Bool) := if vec then B.vector_list else B.register_list

def counter (vec : Bool) := if vec then R.target else R.count

private def exit (vec : Bool) := if vec then Label.vector_init else Label.program

def finish (vec : Bool) := (exit vec).cursor

private def bindCode (vec : Bool) := if vec then B.bind_vector else B.bind_register

/-- Definitional equality with the actual two source cursors. -/
private theorem common (vec : Bool) : start vec =
    .scalar (.assign R.name (.load (.reg R.p))) ::
    .branch ⟨.reg R.name, .eq, .lit 10⟩ (exit vec).bytes ::
    .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.halt.bytes ::
    .branch ⟨.reg R.name, .eq, .load (.lit 1500000)⟩ Label.halt.bytes ::
    .branch ⟨.reg R.name, .eq, .load (.lit 1500003)⟩ Label.halt.bytes ::
    .branch ⟨.reg R.name, .eq, .load (.lit 1500006)⟩ Label.halt.bytes ::
    .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .ne, .lit 0⟩ Label.halt.bytes ::
    .branch ⟨.reg (counter vec), .ge, .lit (cap vec)⟩ Label.halt.bytes :: bindCode vec := by
  cases vec <;> rfl

/-- The literal branch conditions on the machine state (apart from LF). -/
def Guard (vec : Bool) (s : St) : Prop :=
  let x := s.mem (s.regs R.p)
  2000000 ≤ x ∧ x ≠ s.mem 1500000 ∧ x ≠ s.mem 1500003 ∧ x ≠ s.mem 1500006 ∧
    s.mem (x+3) = 0 ∧ s.regs (counter vec) < (cap vec).val

def added (vec : Bool) (s : St) (addr k : Nat) : St :=
  let t := setReg s R.name addr
  let t := setReg t (counter vec) (k+1)
  let t := store t (addr+3) (value vec k)
  setReg t R.p (s.regs R.p + 3)

variable {s : St} {vec : Bool}

theorem exit_run (vec : Bool) (line : s.mem (s.regs R.p) = 10) :
    Run (start vec) s (finish vec) (setReg s R.name 10) := by
  rw [common]
  refine Run.assign ?_
  change Run _ (setReg s R.name (s.mem (s.regs R.p))) _ _
  rw [line]
  exact Run.yes (l := exit vec) rfl Run.refl

private theorem counter_same (vec : Bool) (s : St) :
    (setReg s R.name (s.mem (s.regs R.p))).regs (counter vec) = s.regs (counter vec) := by
  cases vec <;> rfl

private theorem guarded (h : Guard vec s) :
    Run (start vec) s (bindCode vec) (setReg s R.name (s.mem (s.regs R.p))) := by
  rw [common]
  obtain ⟨addr, r, i, g, zero, room⟩ := h
  rw [← counter_same] at room
  refine Run.assign ?_
  refine Run.no (decide_eq_false (show s.mem (s.regs R.p) ≠ 10 by omega)) ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr addr)) ?_
  refine Run.no (decide_eq_false r) (Run.no (decide_eq_false i) (Run.no (decide_eq_false g) ?_))
  exact Run.no (decide_eq_false (not_not_intro zero)) (Run.no (decide_eq_false (Nat.not_le.mpr room)) Run.refl)

private theorem bind_run (vec : Bool) (s : St) (addr : Nat) :
    Run (bindCode vec) (setReg s R.name addr) (start vec) (added vec s addr (s.regs (counter vec))) := by
  cases vec
  · exact Run.assign (Run.store (Run.assign (Run.jump (l := .register_list) Run.refl)))
  · exact Run.store (Run.assign (Run.assign (Run.jump (l := .vector_list) Run.refl)))

theorem add_run (h : Guard vec s) :
    Run (start vec) s (start vec) (added vec s (s.mem (s.regs R.p)) (s.regs (counter vec))) :=
  (guarded h).trans (bind_run vec s _)

/-- First failed check in source order. Neither a partially installed
    name nor a publication store is performed on this iteration. -/
theorem bad_run (notLine : s.mem (s.regs R.p) ≠ 10) (bad : ¬Guard vec s) :
    Run (start vec) s B.halt (setReg s R.name (s.mem (s.regs R.p))) := by
  rw [common]
  refine Run.assign (Run.no (decide_eq_false notLine) ?_)
  let x := s.mem (s.regs R.p)
  by_cases small : x < 2000000
  · exact Run.yes (l := .halt) (decide_eq_true small) Run.refl
  refine Run.no (decide_eq_false small) ?_
  by_cases r : x = s.mem 1500000
  · exact Run.yes (l := .halt) (decide_eq_true r) Run.refl
  refine Run.no (decide_eq_false r) ?_
  by_cases i : x = s.mem 1500003
  · exact Run.yes (l := .halt) (decide_eq_true i) Run.refl
  refine Run.no (decide_eq_false i) ?_
  by_cases g : x = s.mem 1500006
  · exact Run.yes (l := .halt) (decide_eq_true g) Run.refl
  refine Run.no (decide_eq_false g) ?_
  by_cases taken : s.mem (x+3) = 0
  · refine Run.no (decide_eq_false (not_not_intro taken)) ?_
    have full : (cap vec).val ≤ s.regs (counter vec) :=
      Nat.not_lt.mp fun ok => bad ⟨Nat.not_lt.mp small, r, i, g, taken, ok⟩
    rw [← counter_same] at full
    exact Run.yes (l := .halt) (decide_eq_true full) Run.refl
  · exact Run.yes (l := .halt) (decide_eq_true taken) Run.refl

end FormLang.Stage2.RegisterGuest.Pass
