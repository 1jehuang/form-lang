import FormLang.Stage2.HostedProofRun

/-! Slot 21's affine guard records a parsed register at 12020 + r. The
scan visits only the destination field of each four-word ISA row, never
an operand or the opcode. The classification is provisional until the
whole job stream passes. -/
namespace FormLang.Stage2.HostedProof.Guards

/-- Occurrence in a destination slot, not just use as a source register. -/
def Written (m : Nat → Nat) (image rows r : Nat) : Prop :=
  ∃ k < rows, m (image + 1 + 4 * k) = r

theorem record_affine {s : St} {rows : Nat}
    (align : s.regs R.size = 4 * rows) (pos : 0 < rows)
    (image : 12046 < s.regs R.image) (limit : s.regs R.image + s.regs R.size ≤ 16777216)
    (src : 16777216 ≤ s.regs R.src) (room : s.regs R.src + 2 < 33554432)
    (out : s.mem (s.regs R.src + 2) ≤ 26) :
    let r := s.mem (s.regs R.src + 2)
    ∃ t, Run B.record_affine s B.stage t [] ∧
      (∀ i, i ≠ R.index → i ≠ R.p → t.regs i = s.regs i) ∧
      (∀ i, i ≠ 12020 + r → t.mem i = s.mem i) ∧
      (t.mem (12020 + r) = 2 ↔ Written s.mem (s.regs R.image) rows r) ∧
      (t.mem (12020 + r) = 1 ↔ ¬ Written s.mem (s.regs R.image) rows r) := by
  let r := s.mem (s.regs R.src + 2)
  let a := 12020 + r
  have low : a ≤ 12046 := by unfold a r; omega
  have off : a ≠ 9999 := by unfold a; omega
  let u := setReg (store (setReg s R.index a) a 1) R.p (s.regs R.image + 1)
  have path : Run B.record_affine s B.written u [] := by
    unfold B.record_affine
    refine Run.assign ⟨trivial, ⟨⟨trivial, trivial, ?_⟩, room⟩, ?_⟩
      (Run.store off trivial trivial (show a < 33554432 by omega)
        (Run.assign ⟨trivial, trivial, ?_⟩ (Run.label Run.refl)))
    · change s.regs R.src + 2 < 2^64; omega
    · change a < 2^64; omega
    · change s.regs R.image + 1 < 2^64; omega
  have frame : ∀ i, i ≠ R.index → i ≠ R.p → u.regs i = s.regs i := by
    intro i hi hp
    exact (ite_eq_right hp).trans (ite_eq_right hi)
  have idx : u.regs R.index = a := rfl
  have mem : u.mem = Isa.upd s.mem a 1 := rfl
  let k := 0
  have ptr : u.regs R.p = s.regs R.image + 1 + 4*k := rfl
  have prior : ∀ j < k, s.mem (s.regs R.image + 1 + 4*j) ≠ r := by simp [k]
  have lt : k < rows := pos
  have remaining : k + (rows - 1) + 1 = rows := by unfold k; omega
  clear_value u k
  generalize rows - 1 = n at remaining
  induction n using Nat.strongRecOn generalizing k u with
  | ind n ih =>
    have rs := frame R.src (by decide) (by decide)
    have ri := frame R.image (by decide) (by decide)
    have rz := frame R.size (by decide) (by decide)
    have left : u.mem (u.regs R.p) = s.mem (s.regs R.image + 1 + 4*k) := by
      rw [mem, ptr, Isa.upd, ite_eq_right (by omega)]
    have right : u.mem (u.regs R.src + 2) = r := by
      rw [mem, rs, Isa.upd, ite_eq_right (by omega)]
    have safe : u.regs R.p < 33554432 := by omega
    have sr : u.regs R.src + 2 < 33554432 := by omega
    have add : u.regs R.src + 2 < 2^64 := by omega
    by_cases hit : u.mem (u.regs R.p) = u.mem (u.regs R.src + 2)
    · have found : Written s.mem (s.regs R.image) rows r :=
        ⟨k, lt, left.symm.trans (hit.trans right)⟩
      refine ⟨store u a 2, path.silentThen ?_, frame, ?_, ?_, ?_⟩
      · unfold B.written
        refine Run.yes (l := .assigned) (decide_eq_true hit) ⟨trivial, safe⟩
          ⟨⟨trivial, trivial, add⟩, sr⟩ ?_
        change Run B.assigned u B.stage (store u a 2) []
        rw [← idx]
        exact Run.store (show u.regs R.index ≠ 9999 by omega) trivial trivial
          (show u.regs R.index < 33554432 by omega) (Run.label Run.refl)
      · intro i hi
        change Isa.upd u.mem a 2 i = _
        rw [mem, Isa.upd, ite_eq_right hi, Isa.upd, ite_eq_right hi]
      · exact iff_of_true (ite_eq_left (rfl : a = a)) found
      · exact iff_of_false (by change Isa.upd u.mem a 2 a ≠ 1; simp [Isa.upd]) (fun h => h found)
    · let v := setReg u R.p (u.regs R.p + 4)
      have vp : v.regs R.p = u.regs R.p + 4 := rfl
      have vi : v.regs R.image = s.regs R.image := ri
      have vz : v.regs R.size = s.regs R.size := rz
      have next : ∀ j < k+1, s.mem (s.regs R.image + 1 + 4*j) ≠ r := by
        intro j hj
        by_cases h : j = k
        · subst j; rw [left, right] at hit; exact hit
        exact prior j (by omega)
      have inc : u.regs R.p + 4 < 2^64 := by omega
      have bound : v.regs R.image + v.regs R.size < 2^64 := by omega
      by_cases last : rows = k+1
      · have absent : ¬ Written s.mem (s.regs R.image) rows r := by
          rintro ⟨j,hj,eq⟩; exact next j (by omega) eq
        refine ⟨v, path.silentThen ?_, ?_, ?_, ?_, ?_⟩
        · unfold B.written
          exact Run.no (decide_eq_false hit) ⟨trivial,safe⟩ ⟨⟨trivial,trivial,add⟩,sr⟩
            (Run.assign ⟨trivial,trivial,inc⟩ (Run.no
              (decide_eq_false (show ¬ v.regs R.p < v.regs R.image + v.regs R.size by omega))
              trivial ⟨trivial,trivial,bound⟩ (Run.jump (l := .stage) Run.refl)))
        · intro i hi hp; exact (ite_eq_right hp).trans (frame i hi hp)
        · intro i hi; change u.mem i = _; rw [mem, Isa.upd, ite_eq_right hi]
        · exact iff_of_false (by change u.mem a ≠ 2; rw [mem]; simp [Isa.upd]) absent
        · exact iff_of_true (by change u.mem a = 1; rw [mem]; simp [Isa.upd]) absent
      · apply ih (n-1) (by omega) (u := v) (k := k+1)
        all_goals try omega
        all_goals try exact next
        all_goals try exact mem
        all_goals try exact idx
        all_goals try (intro i hi hp; exact (ite_eq_right hp).trans (frame i hi hp))
        apply path.silentThen
        unfold B.written
        exact Run.no (decide_eq_false hit) ⟨trivial,safe⟩ ⟨⟨trivial,trivial,add⟩,sr⟩
          (Run.assign ⟨trivial,trivial,inc⟩ (Run.yes (l := .written)
            (decide_eq_true (show v.regs R.p < v.regs R.image + v.regs R.size by omega))
            trivial ⟨trivial,trivial,bound⟩ Run.refl))

end FormLang.Stage2.HostedProof.Guards
