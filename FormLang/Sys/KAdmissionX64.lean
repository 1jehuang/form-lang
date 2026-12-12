import FormLang.Sys.KAdmission
import FormLang.Backend.X64

namespace FormLang.Sys.KAdmission
open Isa Sys Backend.X64

/-- One past the last protected word, relative to the Sys memory base. -/
def arenaWords := row ⟨65535, by decide⟩ + 7

theorem arena_bounds (t : Tenant) (b : Bool) :
    slot t b + 2 < arenaWords ∧ arenaWords = 720960 := by
  refine ⟨Nat.lt_of_lt_of_le (layout t b).2.2.2.1 ?_, rfl⟩
  change row t + 7 ≤ 720960
  unfold row Kernel.rec Kernel.TT
  omega

private def resident (r : Nat) := (homeO r).isSome && r != 2

/-- Check all operands, including branch tests. Keep r2 free for the arena pointer. -/
def homed : Instr → Bool
  | .basic (.li d _) | .bz d _ => resident d
  | .basic (.ld a b) | .basic (.st a b) => resident a && resident b
  | .basic (.add d a b) | .basic (.sub d a b) => resident d && resident a && resident b
  | .jmp _ => true
  | _ => false

theorem transition_homed (t : Tenant) (b : Bool) (op : Op) :
    (compile (gen (transition t b op))).all homed = true := by
  cases op <;> rfl

/-- SysV (epoch, charge, address of word zero) → decision. Unlike fnCode,
load GP from the third argument instead of embedding an absolute address. -/
def admissionBytes (t : Tenant) (b : Bool) (op : Op) : Except String ByteArray := do
  let body ← lowerA (compile (gen (transition t b op))) (epi ++ [.ret])
  let code := saved.map XInstr.push ++ [.movR GP 2] ++ body
  encodeAll code

def admissionObject (sym : String) (t : Tenant) (b : Bool) (op : Op) : Except String ByteArray := do
  return elfObj sym (← admissionBytes t b op)

end FormLang.Sys.KAdmission
