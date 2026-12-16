import FormLang.Stage2.TermGuestCuts

/-!
# Entry, frame selection and the cold loop

Both the initial clear and the clear after a collection start on arbitrary
RAM. The state at `read` contains exactly the physical memory `boot m` and
both limits come from `profile m`, including on the small-frame path.
-/
namespace FormLang.Stage2.TermGuest
open TermHeap TermMemo

/-- The live state at `read`. No restriction on the scratch registers, on
old continuation words or on uninitialized operands. -/
structure AtRead (s : St) (w : World) (r : Regs) (pc stop fuel : Nat) : Prop extends Loaded s w where
  globals : s.regs R.globals = r.globals
  ctx : s.regs R.ctx = r.ctx
  floor : s.regs R.floor = r.floor
  sp : s.regs R.sp = r.sp
  pc : s.regs R.pc = pc
  stop : s.regs R.endPC = stop
  fuel : s.regs R.fuel = fuel
  k : s.regs R.k = 1600000

private def cleared (s : St) (i : Nat) :=
  setReg {s with mem := clear s.mem i} R.p (slot i)

private theorem advance (s : St) (i : Nat) :
    setReg (store (cleared s i) (slot i) 0) R.p (slot i + 6) = cleared s (i+1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases h : r = R.p <;> simp [cleared, setReg, store, h, (clear_cursor i).2.1]

private theorem clear_prefix (s : St) (i : Nat) (le : i ≤ slots) :
    Run B.cold s (if i < slots then B.clear_memo else B.read) (cleared s i) := by
  induction i with
  | zero => rw [ite_eq_left (by decide)]; exact .assign (.label .refl)
  | succ i ih =>
    have prefixRun := ih (Nat.le_of_lt le)
    rw [ite_eq_left (show i < slots from le)] at prefixRun
    refine prefixRun.trans (.store (.assign ?_))
    change Run _ (setReg (store (cleared s i) (slot i) 0) R.p (slot i + 6)) _ _
    rw [advance]
    split
    · rename_i lt
      exact .yes (decide_eq_true ((clear_cursor (i+1)).2.2.mpr lt)) .refl
    · rename_i full
      exact .no (decide_eq_false (mt (clear_cursor (i+1)).2.2.mp full)) (.label .refl)

/-- Every key word, and only those 16,384 words, is cleared. The register
value one stride past the last store is also the exact loop exit cursor. -/
theorem cold_run (s : St) :
    Run B.cold s B.read (setReg {s with mem := cold s.mem} R.p 2598404) := by
  have all := clear_prefix s slots (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at all
  exact all

private def setup (s : St) : St :=
  setReg (setReg (setReg (setReg s R.globals 0) R.lift 0) R.pc 524288) R.fuel 48000000

private def budget (s : St) :=
  if s.mem 524284 = 524288 then setReg (setup s) R.fuel 192000000 else setup s

private theorem limits (s : St) (cap : s.mem 524288 ≤ (profile s.mem).limit) :
    Run B.entry s B.frame (budget s) := by
  unfold profile at cap
  unfold budget
  refine .assign (.assign (.assign (.assign ?_)))
  split
  · rename_i big
    rw [ite_eq_left big] at cap
    exact .no (decide_eq_false (fun ne => ne big)) (.no (decide_eq_false (Nat.not_lt.mpr cap))
      (.assign (.jump .refl)))
  · rename_i small
    rw [ite_eq_right small] at cap
    exact .yes (decide_eq_true small) (.no (decide_eq_false (Nat.not_lt.mpr cap)) (.label .refl))

/-- An oversized count branches out before touching any memory. -/
theorem oversized (s : St) (bad : (profile s.mem).limit < s.mem 524288) :
    ∃ t, Run B.entry s B.reject t ∧ t.mem = s.mem ∧ t.regs R.globals = 0 := by
  refine ⟨setup s, .assign (.assign (.assign (.assign ?_))), rfl, rfl⟩
  unfold profile at bad
  split at bad
  · rename_i big
    exact .no (decide_eq_false (fun ne => ne big)) (.yes (decide_eq_true bad) .refl)
  · rename_i small
    exact .yes (decide_eq_true small) (.yes (decide_eq_true bad) .refl)

private def framed (s : St) : St :=
  let p := s.regs R.pc
  let s := setReg s R.endPC (s.mem p + s.mem p + p + 1)
  let s := setReg (setReg (setReg s R.pc (p+1)) R.sp 100000) R.floor 100000
  let s := setReg (setReg s R.ctx 50000) R.heap 2600000
  let s := setReg (store s 9902 9800000) R.k 1600000
  setReg (store (store s 9900 0) 9901 0) R.slots 0

private theorem frame_run (s : St) : Run B.frame s B.cold (framed s) := by
  exact .assign (.assign (.assign (.assign (.assign (.assign
    (.store (.assign (.store (.store (.assign (.label .refl)))))))))))

/-- The action window starts at the actual next input word. In particular,
no input-load, cleared memory, continuation or fuel hypothesis is needed. -/
theorem boot_run (s : St) (cap : s.mem 524288 ≤ (profile s.mem).limit) :
    ∃ t, Run B.entry s B.read t ∧
      AtRead t (boot s.mem) (regs TermKernel.initial) 524289 (endPC s.mem) (profile s.mem).depth ∧
      t.regs R.lift = 0 ∧ t.regs R.p = 2598404 := by
  refine ⟨_, (limits s cap).trans ((frame_run _).trans (cold_run _)), ?_⟩
  unfold budget profile
  split <;> exact ⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

end FormLang.Stage2.TermGuest
