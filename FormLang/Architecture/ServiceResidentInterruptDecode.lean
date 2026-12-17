import FormLang.Architecture.ServiceResidentFence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLoadedText (decodeAt)

/-- Exact live prefix in the fixed 64-bit projection. A pending RET has no next byte PC. -/
def drive : Nat → Nat → XSt → Option (Nat × XSt)
  | 0, pc, x => some (pc, x)
  | n+1, pc, x =>
    match decodeAt (bytes x) pc with
    | none => none
    | some (i, k) =>
      if 0x200030 ≤ pc ∧ 0 < k ∧ pc + k ≤ 0x2001a2 then
        match Guest.Fetch.byteNext ((pc : Int) + k) x i with
        | some (.ofNat q) => drive n q (exec1 i x)
        | _ => none
      else none

theorem drive_iff {n pc p : Nat} {x w : XSt} :
    drive n pc x = some (p,w) ↔ Live pc x p w n := by
  induction n generalizing pc x with
  | zero =>
    constructor
    · intro h
      simp only [drive, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done
    · intro h; cases h; rfl
  | succ n ih =>
    rw [drive]
    constructor
    · intro h
      split at h
      · contradiction
      next i k dec =>
        split at h
        next bounds =>
          split at h
          next q jump => exact .step bounds.1 bounds.2.1 bounds.2.2 dec jump (ih.mp h)
          · contradiction
        · contradiction
    · intro h
      cases h with
      | step lo pos hi dec jump tail =>
        rw [dec]
        simp only [ite_eq_left (And.intro lo (And.intro pos hi)), jump]
        exact ih.mpr tail

#print axioms drive_iff
end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
