import FormLang.Stage2.RegisterGuestSafeDeclNames
import FormLang.Stage2.RegisterGuestSafeVectorReserve

/-!
# Safety from `declaration` to the statement loop

The two keyword matches justify consuming the corresponding tape entries.
All three scalar-only exits leave the line feed in place. The vector exit
uses the same guarded reservation loop as a vector statement.
-/
namespace FormLang.Stage2.RegisterGuest.Safety
namespace Decl

variable {heap stop : Nat} {s : St}

private theorem vectorInit (body : BodyCut) (h : BodyStart heap stop s)
    (target : s.regs R.target ≤ 16) : Guard B.vector_init s := by
  refine .skip ⟨trivial,trivial⟩ (.assign trivial (.assign trivial (.assign trivial ?_)))
  refine .assign (by reg_bounds) (.jump ?_)
  exact Body.reserve_start ⟨h.tape,h.code,h.lo,h.hi,h.align,h.pc_lo,h.pc_hi,h.pc_align,
    h.cursor,h.space,h.count⟩ body

private theorem vectors (body : BodyCut) (h : Frame heap stop (s.regs R.p) s.mem)
    (count : s.regs R.count ≤ 26) (line : s.mem (s.regs R.p) = 10)
    (pc : s.regs R.pc = 10000) (cursor : s.regs R.cursor = 1048576) : Guard B.vectors s := by
  have scalar : Guard B.scalar_only s :=
    .skip ⟨trivial,trivial⟩ (.label (body (h.body count pc cursor)))
  have := h.bound
  refine .branch (by reg_bounds) (fun _ => scalar) ?_
  intro matchKey
  have key : s.mem (s.regs R.p+3) = s.mem 1500009 :=
    Decidable.of_not_not (of_decide_eq_false matchKey)
  have moved := (h.step (by omega)).step (by rw [key]; exact h.vectors)
  iterate 2 refine .branch (by reg_bounds) (fun _ => scalar) (fun _ => ?_)
  refine .assign (by reg_bounds) (.assign trivial (.label ?_))
  exact vectorList moved count pc cursor (Nat.zero_le _) (vectorInit body)

end Decl

/-- No declaration syntax or successful compilation is assumed. -/
theorem declaration (body : BodyCut) : DeclCut := by
  intro heap stop s h
  have start : Decl.Frame heap stop (s.regs R.p) s.mem := by
    rw [h.p]
    exact ⟨h.tape,Nat.le_refl _,h.tape.stop_lo,by decide,h.vectors_ne⟩
  have := start.bound
  refine .check (by reg_bounds) ?_
  intro matchKey
  have key : s.mem (s.regs R.p) = s.mem 1500000 :=
    Decidable.of_not_not (of_decide_eq_false matchKey)
  have moved := start.step (by rw [key]; exact h.registers_ne)
  refine .skip (by reg_bounds) (.assign (by reg_bounds) (.assign trivial (.label ?_)))
  refine Decl.registerList moved (Nat.zero_le _) ?_
  intro t frame count line
  exact .assign trivial (.assign trivial (.assign trivial (Decl.vectors body frame count line rfl rfl)))

end FormLang.Stage2.RegisterGuest.Safety
