import FormLang.Stage2.SimdGuestDecisionHeader

/-! Setup does not require a legal reservation. Describe the five lookup
regions by intervals and prove the two loops construct those regions on
arbitrary memory. The fixed pointers survive both loops. -/
namespace FormLang.Stage2.SimdGuest.Decision

private def fill (m : Memory) (base n : Nat) (f : Nat → Nat) : Memory :=
  fun a => if base ≤ a ∧ a < base + n then f (a - base) else m a

private theorem fill_zero (m : Memory) (base : Nat) (f : Nat → Nat) : fill m base 0 f = m := by
  funext a
  exact ite_eq_right (by omega)

private theorem fill_succ (m : Memory) (base n : Nat) (f : Nat → Nat) :
    fill m base (n+1) f = Isa.upd (fill m base n f) (base+n) (f n) := by
  funext a
  simp only [fill, Isa.upd]
  split
  · split
    · congr 1; omega
    · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem fill_upd (m : Memory) (base n : Nat) (f : Nat → Nat) (a v : Nat) (lo : a < base) :
    fill (Isa.upd m a v) base n f = Isa.upd (fill m base n f) a v := by
  funext i
  simp only [fill, Isa.upd]
  split
  · rw [ite_eq_right (by omega)]
  · rfl

private def vectors (m : Memory) (n : Nat) : Memory :=
  fill (fill (fill m 8950000 n (256 * ·)) 8950100 n (2097152 * ·)) 8950200 n (65536 * ·)

private def homes (m : Memory) (n : Nat) : Memory :=
  fill m 8950300 n (fun i => 163840 + 32768 * i)

private def opcodes (m : Memory) : Memory :=
  let m := Isa.upd (Isa.upd m 8950422 33554519) 8950423 167772247
  let m := Isa.upd (Isa.upd m 8950424 2516590679) 8950425 637534295
  let m := Isa.upd (Isa.upd m 8950426 704643159) 8950427 771752023
  Isa.upd (Isa.upd m 8950428 2516582487) 8950429 2717909079

def setupRAM (m : Memory) := opcodes (homes (vectors m 16) 27)

private theorem below (m : Memory) {a : Nat} (h : a < 8950422) : opcodes m a = m a := by
  simp only [opcodes, Isa.upd]
  repeat rw [ite_eq_right (by omega)]

theorem setup_low (m : Memory) {a : Nat} (h : a < 8950000) : setupRAM m a = m a := by
  rw [setupRAM, below _ (by omega)]
  simp only [homes, vectors, fill]
  repeat rw [ite_eq_right (by omega)]

theorem setup_tables (m : Memory) : Tables (setupRAM m) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    intro i hi
    rw [setupRAM, below _ (by omega)]
    simp only [homes, vectors, fill]
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem vectors_step (m : Memory) {i : Nat} (hi : i < 16) :
    vectors m (i+1) = Isa.upd (Isa.upd (Isa.upd (vectors m i)
      (8950000+i) (256*i)) (8950100+i) (2097152*i)) (8950200+i) (65536*i) := by
  simp (disch := omega) only [vectors, fill_succ, fill_upd]

private def vectorState (s : St) (i : Nat) : St :=
  let t := {s with mem := vectors s.mem i}
  let t := setReg (setReg t R.i i) R.val (256*i)
  setReg (setReg t R.j (2097152*i)) R.k (65536*i)

private def fieldStep (s : St) : St :=
  let t := store s (8950000 + s.regs R.i) (s.regs R.val)
  let t := store t (8950100 + s.regs R.i) (s.regs R.j)
  let t := store t (8950200 + s.regs R.i) (s.regs R.k)
  let t := setReg t R.i (s.regs R.i + 1)
  let t := setReg t R.val (s.regs R.val + 256)
  let t := setReg t R.j (s.regs R.j + 2097152)
  setReg t R.k (s.regs R.k + 65536)

private theorem field_step (s : St) {i : Nat} (hi : i < 16) :
    fieldStep (vectorState s i) = vectorState s (i+1) := by
  apply NamedScalar.State.ext
  · funext r
    by_cases hk : r = R.k
    · subst r; change 65536*i + 65536 = 65536*(i+1); omega
    by_cases hj : r = R.j
    · subst r; change 2097152*i + 2097152 = 2097152*(i+1); omega
    by_cases hv : r = R.val
    · subst r; change 256*i + 256 = 256*(i+1); omega
    by_cases hr : r = R.i
    · subst r; rfl
    simp only [fieldStep, vectorState, setReg, store, ite_eq_right hk, ite_eq_right hj,
      ite_eq_right hv, ite_eq_right hr]
  · exact (vectors_step s.mem hi).symm

private theorem fields_loop (s : St) (i : Nat) (hi : i < 16) :
    Run B.fields (vectorState s i) B.homes (vectorState s 16) := by
  let step := fieldStep (vectorState s i)
  refine .store (.store (.store (.assign (.assign (.assign (.assign ?_))))))
  change Run (B.fields.drop 7) step _ _
  unfold step
  rw [field_step s hi]
  by_cases more : i+1 < 16
  · exact .yes (l := .fields) (decide_eq_true more) (fields_loop s (i+1) more)
  · refine .no (decide_eq_false more) ?_
    rw [show i+1 = 16 by omega]
    exact .refl
termination_by 16 - i

private theorem fields_path (s : St) : Run B.setup s B.homes (vectorState s 16) := by
  refine .assign (.assign (.assign (.assign (.label ?_))))
  have start := fields_loop s 0 (by decide)
  have eq : vectors s.mem 0 = s.mem := by simp only [vectors, fill_zero]
  unfold vectorState at start
  rw [eq] at start
  exact start

private def homeState (s : St) (i : Nat) : St :=
  let t := {s with mem := homes s.mem i}
  setReg (setReg t R.i i) R.val (163840 + 32768*i)

private def homeStep (s : St) : St :=
  let t := store s (8950300 + s.regs R.i) (s.regs R.val)
  let t := setReg t R.val (s.regs R.val + 32768)
  setReg t R.i (s.regs R.i + 1)

private theorem home_step (s : St) (i : Nat) :
    homeStep (homeState s i) = homeState s (i+1) := by
  apply NamedScalar.State.ext
  · funext r
    by_cases hv : r = R.val
    · subst r
      change 163840 + 32768*i + 32768 = 163840 + 32768*(i+1)
      omega
    by_cases hi : r = R.i
    · subst r; rfl
    simp only [homeStep, homeState, setReg, store, ite_eq_right hi, ite_eq_right hv]
  · exact (fill_succ s.mem 8950300 i (fun j => 163840 + 32768*j)).symm

private theorem homes_loop (s : St) (i : Nat) (hi : i < 27) :
    Run B.home (homeState s i) B.opcodes (homeState s 27) := by
  refine .store (.assign (.assign ?_))
  change Run (B.home.drop 3) (homeStep (homeState s i)) _ _
  rw [home_step]
  by_cases more : i+1 < 27
  · exact .yes (l := .home) (decide_eq_true more) (homes_loop s (i+1) more)
  · refine .no (decide_eq_false more) ?_
    rw [show i+1 = 27 by omega]
    exact .refl
termination_by 27 - i

private theorem home_path (s : St) : Run B.homes s B.opcodes (homeState s 27) := by
  refine .assign (.assign (.label ?_))
  have start := homes_loop s 0 (by decide)
  have eq : homes s.mem 0 = s.mem := fill_zero _ _ _
  unfold homeState at start
  rw [eq] at start
  exact start

private theorem opcode_path (s : St) : Run B.opcodes s B.cursors {s with mem := opcodes s.mem} :=
  .store (.store (.store (.store (.store (.store (.store (.store .refl)))))))

/-- No precondition on the old temporary tables or registers. -/
theorem setup_path (s : St) : ∃ t, Run B.setup s B.cursors t ∧ t.mem = setupRAM s.mem ∧
    ∀ r, r ≠ R.i → r ≠ R.j → r ≠ R.k → r ≠ R.val → t.regs r = s.regs r := by
  refine ⟨_, (fields_path s).trans ((home_path _).trans (opcode_path _)), rfl, ?_⟩
  intro r hi hj hk hv
  simp only [homeState, vectorState, setReg, ite_eq_right hi, ite_eq_right hj,
    ite_eq_right hk, ite_eq_right hv]

end FormLang.Stage2.SimdGuest.Decision
