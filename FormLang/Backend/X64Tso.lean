import FormLang.Backend.X64Enc
import FormLang.Sys.TsoFence

/-!
# M4: check the bytes of straight-line Sys thread bodies

Match the whole body, not a search for the MFENCE byte sequence. `admit`
checks that the actual bytes are the output of the supported lowering, and
that the corresponding TSO thread passes the SC discipline. The decoder
result and the SC result are separate: instruction selection, not an x86
concurrency refinement theorem. No prologue, epilogue, branches or ELF.
-/
namespace FormLang.Backend.X64.TsoCheck
open Sys.Tso

def lower : List TOp → Option (List XInstr)
  | [] => some []
  | .basic b :: p => do
    let head ← (lowerB b).toOption
    return head ++ (← lower p)
  | _ => none

theorem lower_ok {p code} (h : lower p = some code) : ∀ i ∈ code, XOk i := by
  induction p generalizing code with
  | nil => simp [lower] at h; simp [h]
  | cons op p ih =>
    cases op with
    | basic b =>
      cases e : lowerB b with
      | error => simp [Except.toOption,lower,e] at h
      | ok xs =>
        cases g : lower p with
        | none => simp [Except.toOption,lower,e,g] at h
        | some ys =>
          simp [Except.toOption,lower,e,g] at h
          subst code
          intro i hi
          rcases List.mem_append.mp hi with ha|ha
          · exact lowerB_xok e i ha
          · exact ih g i ha
    | _ => simp [lower] at h

def emit (p : List TOp) : Option (List UInt8) := do
  let code ← lower p
  (encFrom code 0 code).toOption

def admit (p : List TOp) (bytes : List UInt8) : Bool :=
  SC.scan .clean p && decide (emit p = some bytes)

theorem admitted_decode {p bytes} (h : admit p bytes) :
    ∃ code, lower p = some code ∧ bytes.length = bpos code code.length ∧
      ∀ k (hk : k < code.length),
        dec ((bytes.map UInt8.toNat).drop (bpos code k)) =
          some (withRel (relAt code k code[k]) code[k], blen code[k]) ∧ brOk code k code[k] = true := by
  have he := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  unfold emit at he
  cases g : lower p with
  | none => simp [g] at he
  | some code =>
    cases e : encFrom code 0 code with
    | error => simp [Except.toOption,g,e] at he
    | ok bs =>
      simp [Except.toOption,g,e] at he
      subst bytes
      exact ⟨code,rfl,encodeAll_dec e (lower_ok g)⟩

theorem admitted_sc {c d : Cfg} (image : Th → List UInt8)
    (h : ∀ t ∈ c.ths, t.buf = [] ∧ admit t.prog (image t))
    (fin : Final d) : Reach c d ↔ SC.Runs c d := by
  apply SC.final_iff _ fin
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨e,ok⟩ := h t ht
  exact Bool.and_eq_true_iff.mpr ⟨by simp [e],(Bool.and_eq_true_iff.mp ok).1⟩

/-- Removing the emitted fence fails byte admission. Removing it also from
source fails the register-aware scan, even when the new bytes match. -/
theorem fence_control :
    admit [stX,.basic .fence,ldY 4] ((emit [stX,.basic .fence,ldY 4]).getD []) ∧
    admit [stX,.basic .fence,ldY 4] ((emit [stX,ldY 4]).getD []) = false ∧
    admit [stX,ldY 4] ((emit [stX,ldY 4]).getD []) = false := by decide +kernel

end FormLang.Backend.X64.TsoCheck
