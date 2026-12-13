import FormLang.Stage2.NativeBranchFormat
import FormLang.Sys.Encode

/-! Arithmetic contracts for the second pass in NativeBranch. These concern
index checks and signed word displacements, not execution of the Sys loop. -/
namespace FormLang.Stage2.NativeBranch
open Backend.Rv64 NativeBranchFormat

/-- For canonical records the truncated-subtraction guards in `resolve` are
exactly the reference target test, including the terminal ECALL. -/
theorem target_guard (pc count : Nat) (d : Int) (h : pc ≤ count) :
    (if (Isa.encInt d).1 = 0 then (Isa.encInt d).2 - (count - pc) = 0
     else (Isa.encInt d).2 - pc = 0 ∧ (Isa.encInt d).2 ≠ 0) ↔
    0 ≤ (pc : Int) + d ∧ (pc : Int) + d ≤ count := by
  unfold Isa.encInt
  split <;> simp <;> omega

/-- Signed-range check performed by `patch` on absolute word addresses. -/
def inRange (pc target half : Nat) : Prop :=
  if pc ≤ target then (target - pc) - (half - 1) = 0 else (pc - target) - half = 0

/-- The positive maximum is one instruction smaller than the negative one. -/
theorem branch_guard (pc target : Nat) :
    inRange pc target 1024 ↔ fits (4 * ((target : Int) - pc)) 13 = true := by
  simp [inRange, fits]; split <;> omega

theorem jump_guard (pc target : Nat) :
    inRange pc target 262144 ↔ fits (4 * ((target : Int) - pc)) 21 = true := by
  simp [inRange, fits]; split <;> omega

/-- Negative edges are complemented in instruction units before routing the bits. -/
def residue (pc target half : Nat) : Nat :=
  if pc ≤ target then target - pc else 2 * half - (pc - target)

private theorem residue_eq (pc target half : Nat) (hp : 0 < half)
    (h : inRange pc target half) :
    residue pc target half = (target + 2 * half - pc) % (2 * half) := by
  unfold residue
  unfold inRange at h
  split <;> split at h
  · rw [show target + 2*half - pc = target - pc + 2*half by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · omega
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem branch_fields (pc target r : Nat) (hr : r ≤ 26) (h : inRange pc target 1024) :
    bWord (4 * residue pc target 1024) 0 (5+r) 0 =
      (RInstr.beq (5+r) 0 ((target : Int) - pc)).encode := by
  rw [residue_eq pc target 1024 (by decide) h]
  exact bz_word pc target r hr (by unfold inRange at h; split at h <;> omega)

theorem jump_fields (pc target : Nat) (h : inRange pc target 262144) :
    jWord (4 * residue pc target 262144) 0 = (RInstr.j ((target : Int) - pc)).encode := by
  rw [residue_eq pc target 262144 (by decide) h]
  exact jmp_word pc target (by unfold inRange at h; split at h <;> omega)

end FormLang.Stage2.NativeBranch
