import FormLang.Stage2.SimdGuestSafetyFrame

/-! The scalar path only adds a field to an old PC after bounding that
field. In particular the full-width literal case never adds its operand.
The scalar width is a difference of two arbitrary table words. -/
namespace FormLang.Stage2.SimdGuest.Safety

variable {base : Nat} {s : St}

private theorem arithmetic (h : Active base s) (out : Emits base) : Guard B.arithmetic s :=
  .skip ⟨trivial,trivial⟩ (.skip ⟨trivial,trivial⟩ (.jump (l := .emit) (out h)))

private theorem memory (h : Active base s) (out : Emits base) : Guard B.memory s :=
  .skip ⟨trivial,trivial⟩ (.skip ⟨trivial,trivial⟩ (.skip ⟨trivial,trivial⟩
    (.jump (l := .emit) (out h))))

private theorem jump (h : Active base s) (out : Emits base) : Guard B.jump s := by
  refine .skip ⟨trivial,trivial⟩ (.check ⟨trivial,trivial⟩ ?_)
  intro hit
  have small : ¬ s.regs R.a > 16384 := of_decide_eq_false hit
  have := h.1.pc
  refine .branch (l := .backward) ⟨trivial,trivial⟩ ?_ ?_
  · exact fun _ => .skip ⟨trivial,trivial⟩ (.assign ⟨trivial,trivial⟩ (.jump (l := .emit) (out h)))
  · exact fun _ => .skip ⟨trivial,trivial⟩ (.assign (by simd_bounds) (.jump (l := .emit) (out h)))

private theorem scalar_done (h : Active base s) (out : Emits base)
    (stop : s.regs R.rv + s.regs R.width ≤ s.regs R.end) : Guard B.scalar_done s := by
  have := h.1.1.stop_hi
  have moved := h.move stop
  refine .assign (by simd_bounds) (.skip ⟨trivial,trivial⟩ ?_)
  refine .branch (l := .literal) ⟨trivial,trivial⟩
    (fun _ => .skip ⟨trivial,trivial⟩ (.jump (l := .emit) (out moved))) (fun _ => ?_)
  refine .branch (l := .subtract) ⟨trivial,trivial⟩
    (fun _ => .skip ⟨trivial,trivial⟩ (.label (arithmetic moved out))) (fun _ => ?_)
  refine .branch (l := .memory) ⟨trivial,trivial⟩ (fun _ => memory moved out) (fun _ => ?_)
  refine .branch (l := .memory) ⟨trivial,trivial⟩ (fun _ => memory moved out) (fun _ => ?_)
  refine .skip ⟨trivial,trivial⟩
    (.branch (l := .jump) ⟨trivial,trivial⟩ (fun _ => jump moved out) (fun _ => ?_))
  refine .branch (l := .arithmetic) ⟨trivial,trivial⟩ (fun _ => arithmetic moved out)
    (fun _ => .skip ⟨trivial,trivial⟩ (.check ⟨trivial,trivial⟩ ?_))
  intro hit
  have small : ¬ s.regs R.b > 16384 := of_decide_eq_false hit
  have := h.1.pc
  exact .assign (by simd_bounds) (.jump (l := .emit) (out moved))

private theorem scalar_words {s : St} (h : Active base s) (out : Emits base)
    (stop : s.regs R.rv + s.regs R.width ≤ s.regs R.end)
    (width : s.regs R.width ≤ 8) (i : s.regs R.i < 8) : Guard B.scalar_words s := by
  have := h.1.rv
  refine .skip (by simd_bounds) (.assign (by simd_bounds)
    (.branch (l := .scalar_words) ⟨trivial,trivial⟩ ?_ (fun _ => scalar_done h out stop)))
  intro hit
  have more : s.regs R.i + 1 < s.regs R.width := of_decide_eq_true hit
  exact scalar_words h out stop width (Nat.lt_of_lt_of_le more width)
termination_by 8 - s.regs R.i
decreasing_by
  change 8 - (s.regs R.i + 1) < _
  omega

theorem scalar (h : Active base s) (out : Emits base) : Guard B.scalar s := by
  let pos := s.regs R.table + s.regs R.pc
  let t := setReg s R.width (s.mem (pos + 1) - s.mem pos)
  have table := h.1.1.table_hi
  have pc := h.1.pc
  refine .skip ⟨trivial,trivial⟩ (.assign (by simd_bounds)
    (.skip ⟨trivial,trivial⟩ (.check ⟨trivial,trivial⟩ ?_)))
  intro hit
  have width : t.regs R.width ≤ 8 := Nat.le_of_not_lt (of_decide_eq_false hit)
  have rv : t.regs R.rv ≤ 8900000 := h.1.rv
  change Guard (.branch _ _ :: _) t
  refine .check (by simd_bounds) ?_
  intro limit
  have stop : t.regs R.rv + t.regs R.width ≤ t.regs R.end :=
    Nat.le_of_not_lt (of_decide_eq_false limit)
  exact .assign trivial (.label (scalar_words h out stop width (show 0 < 8 by decide)))

end FormLang.Stage2.SimdGuest.Safety
