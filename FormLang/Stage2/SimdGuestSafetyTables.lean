import FormLang.Stage2.SimdGuestSafetyRecord

/-! Bound the table values by induction on the initialized prefix of each
slice. There is no assumption about the previous contents of any cell. -/
namespace FormLang.Stage2.SimdGuest.Safety

/-- The setup loops preserve the checked layout and the plan pointer. -/
def Initial (s : St) := Layout s ∧ s.regs R.plan ≤ s.regs R.image ∧
  s.regs R.image ≤ s.regs R.body ∧ s.regs R.body ≤ s.regs R.image + 65536

private def Filled (m : Nat → Nat) (fields homes ops : Nat) := ∀ a,
  (8950000 ≤ a ∧ a < 8950000 + fields) ∨ (8950100 ≤ a ∧ a < 8950100 + fields) ∨
  (8950200 ≤ a ∧ a < 8950200 + fields) ∨ (8950300 ≤ a ∧ a < 8950300 + homes) ∨
  (8950422 ≤ a ∧ a < 8950422 + ops) → m a < 2^32

variable {s : St} {i : Nat}

private theorem cursors (init : Initial s) (done : Filled s.mem 16 27 8) : Guard B.cursors s := by
  iterate 5 refine .assign trivial ?_
  exact .label (record ⟨init.1,⟨init.2.1,init.1.body_le,init.2.2.1,init.2.2.2,
    Nat.le_refl 0,rfl⟩,done⟩)

private theorem opcode {a v : Fin (2^64)} {q : Cursor}
    (init : Initial s) (fill : Filled s.mem 16 27 i) (pos : a.val = 8950422 + i)
    (idx : i < 8) (small : v.val < 2^32)
    (tail : ∀ t, Initial t → Filled t.mem 16 27 (i+1) → Guard q t) :
    Guard (.scalar (.store (.lit a) (.lit v)) :: q) s := by
  have bound : a.val < LinuxSeed.guestWords := by unfold LinuxSeed.guestWords; omega
  refine .store ⟨trivial,trivial,bound⟩ (tail _ init ?_)
  intro k hk
  change Isa.upd s.mem a.val v.val k < 2^32
  unfold Isa.upd
  split
  · exact small
  · exact fill k (by omega)

private theorem opcodes (init : Initial s) (fill : Filled s.mem 16 27 0) : Guard B.opcodes s := by
  iterate 8
    refine opcode init fill rfl (by decide) (by decide) ?_
    intro t init fill
  exact cursors init fill

private def homeStep (s : St) :=
  let t := store s (8950300 + s.regs R.i) (s.regs R.val)
  setReg (setReg t R.val (s.regs R.val + 32768)) R.i (s.regs R.i + 1)

private theorem home {s : St} (init : Initial s) (fill : Filled s.mem 16 (s.regs R.i) 0)
    (idx : s.regs R.i < 27) (val : s.regs R.val = 163840 + 32768 * s.regs R.i) :
    Guard B.home s := by
  have grew : Filled (homeStep s).mem 16 (s.regs R.i + 1) 0 := by
    intro a ha
    simp only [homeStep,setReg,store,Isa.upd]
    split
    · omega
    · exact fill _ (by omega)
  refine .store (by simd_bounds) (.assign (by simd_bounds) (.assign (by simd_bounds)
    (.branch (l := .home) ⟨trivial,trivial⟩ ?_ ?_)))
  · intro hit
    have more : s.regs R.i + 1 < 27 := of_decide_eq_true hit
    refine home (s := homeStep s) init grew more ?_
    change s.regs R.val + 32768 = 163840 + 32768 * (s.regs R.i + 1)
    omega
  · intro miss
    have last : ¬ s.regs R.i + 1 < 27 := of_decide_eq_false miss
    rw [show s.regs R.i + 1 = 27 by omega] at grew
    exact opcodes (s := homeStep s) init grew
termination_by 27 - s.regs R.i
decreasing_by
  change 27 - (s.regs R.i + 1) < _
  omega

private theorem homes (init : Initial s) (fill : Filled s.mem 16 0 0) : Guard B.homes s :=
  .assign trivial (.assign trivial (.label (home init fill (show 0 < 27 by decide) rfl)))

private def fieldStep (s : St) :=
  let t := store s (8950000 + s.regs R.i) (s.regs R.val)
  let t := store t (8950100 + s.regs R.i) (s.regs R.j)
  let t := store t (8950200 + s.regs R.i) (s.regs R.k)
  let t := setReg t R.i (s.regs R.i + 1)
  let t := setReg t R.val (s.regs R.val + 256)
  let t := setReg t R.j (s.regs R.j + 2097152)
  setReg t R.k (s.regs R.k + 65536)

private theorem grew_fields (fill : Filled s.mem (s.regs R.i) 0 0)
    (vd : s.regs R.val < 2^32) (vs2 : s.regs R.j < 2^32) (vs1 : s.regs R.k < 2^32) :
    Filled (fieldStep s).mem (s.regs R.i + 1) 0 0 := by
  intro a ha
  simp only [fieldStep,setReg,store,Isa.upd]
  split
  · exact vs1
  split
  · exact vs2
  split
  · exact vd
  exact fill _ (by omega)

private theorem fields {s : St} (init : Initial s) (fill : Filled s.mem (s.regs R.i) 0 0)
    (idx : s.regs R.i < 16) (vd : s.regs R.val = 256 * s.regs R.i)
    (vs2 : s.regs R.j = 2097152 * s.regs R.i) (vs1 : s.regs R.k = 65536 * s.regs R.i) :
    Guard B.fields s := by
  have grew := grew_fields fill (by omega) (by omega) (by omega)
  iterate 3 refine .store (by simd_bounds) ?_
  iterate 4 refine .assign (by simd_bounds) ?_
  refine .branch (l := .fields) ⟨trivial,trivial⟩ ?_ ?_
  · intro hit
    have more : s.regs R.i + 1 < 16 := of_decide_eq_true hit
    refine fields (s := fieldStep s) init grew more ?_ ?_ ?_
    · change s.regs R.val + 256 = 256 * (s.regs R.i + 1); omega
    · change s.regs R.j + 2097152 = 2097152 * (s.regs R.i + 1); omega
    · change s.regs R.k + 65536 = 65536 * (s.regs R.i + 1); omega
  · intro miss
    have last : ¬ s.regs R.i + 1 < 16 := of_decide_eq_false miss
    rw [show s.regs R.i + 1 = 16 by omega] at grew
    exact homes (s := fieldStep s) init grew
termination_by 16 - s.regs R.i
decreasing_by
  change 16 - (s.regs R.i + 1) < _
  omega

theorem setup (init : Initial s) : Guard B.setup s := by
  have empty : Filled s.mem 0 0 0 := by intro a ha; omega
  iterate 4 refine .assign trivial ?_
  exact .label (fields init empty (show 0 < 16 by decide) rfl rfl rfl)

end FormLang.Stage2.SimdGuest.Safety
