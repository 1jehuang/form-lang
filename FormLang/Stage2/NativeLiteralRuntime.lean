import FormLang.Stage2.NativeLiteralProof
import FormLang.Stage2.NativeRuntime

namespace FormLang.Stage2.NativeLiteral
open Isa

/-- Registers the literal emitter can modify, including the output cursor. -/
def clobbered (r : Nat) : Bool :=
  r == 2 || r == 3 || (5 ≤ r && r ≤ 9) || (13 ≤ r && r ≤ 20)

private def allowed (mask : Nat → Bool) : Instr → Bool
  | .basic (.li r _) | .basic (.add r ..) | .basic (.sub r ..)
  | .basic (.ld r _) | .basic (.ldw _ r _) => mask r
  | _ => true

private theorem frame {C : List Instr} {pc pc' s t c} (mask : Nat → Bool)
    (ok : C.all (allowed mask) = true) (run : Steps C pc s pc' t c)
    (r : Nat) (keep : mask r = false) : t.regs r = s.regs r := by
  induction run with
  | refl => rfl
  | @step pc s i _ t _ _ _ _ fetch step _ ih =>
    have valid : allowed mask i = true := by
      unfold Isa.fetch at fetch
      split at fetch
      · exact List.all_eq_true.mp ok i (List.mem_of_getElem? fetch)
      · contradiction
    rw [ih]
    cases i with
    | bz | jmp => simp [stepI] at step; rw [← step.2.1]
    | basic b =>
      simp only [stepI,Prod.mk.injEq] at step
      rw [← step.2.1]
      have different : ∀ d, mask d = true → r ≠ d := by
        intro d h e
        subst d
        simp [keep] at h
      cases b <;> first | rfl | (simp only [allowed] at valid; simp [execB, upd, different _ valid])

private theorem writes : (compile (Sys.gen emit)).all (allowed clobbered) = true := by
  decide +kernel

/-- Frame for *any* execution of the actual compiled emitter, including the
first-pass input, record count, error flag and relocation table cursor. -/
theorem emit_frame {s t c} (run : Steps (compile (Sys.gen emit)) 0 s
    (compile (Sys.gen emit)).length t c) (r : Nat) (keep : clobbered r = false) :
    t.regs r = s.regs r := frame clobbered writes run r keep

end FormLang.Stage2.NativeLiteral
