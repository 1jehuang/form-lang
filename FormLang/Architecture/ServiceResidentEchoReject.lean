import FormLang.Architecture.ServiceResidentEchoPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private def overhead : Field → Nat
  | .nonce => 53 | .number => 86 | .owner => 30

private theorem bounds {w st d i r j ok bs n} (a : Part w st d i r j ok bs n) :
    bs.length ≤ w.size ∧ i+bs.length ≤ j ∧ i < j ∧ j ≤ i+1000000*w.size ∧
    9 ≤ w.cost ok n ∧ w.cost ok n ≤ 8*(j-i)+overhead w := by
  have s := Part.size a
  have t := a.range.2.2
  cases ok with
  | false =>
    have lt : bs.length < w.size := Nat.lt_of_le_of_ne s.1 (fun e => Bool.noConfusion (s.2.mpr e))
    have h := a.failure
    cases w <;> simp [Field.reader, Field.size, Field.cost, Field.setup, Field.back,
      overhead] at h t ⊢ <;> simp only [Field.size] at lt <;> omega
  | true =>
    have eq := s.2.mp rfl
    have full := a.full
    rw [full] at a
    have h := a.success
    rw [ServiceResident.Raw.window_length] at h
    cases w <;> simp [Field.reader, Field.size, Field.cost, Field.setup, Field.back,
      Field.tests, overhead] at h eq t ⊢
    · omega
    all_goals obtain ⟨_,_,_,_⟩ := h; omega

theorem Plan.refusal {st d v i r j l n} (p : Plan st d v fields i r j l false n) :
    r ≤ l ∧ l ≤ r+17 ∧ i+(l-r) ≤ j ∧ i < j ∧ j ≤ i+17000000 ∧
    9 ≤ n ∧ n ≤ 8*(j-i)+169 ∧ n ≤ 136000169 := by
  unfold fields at p
  cases p with
  | stop a _ =>
    have x := bounds a
    simp only [Field.size, overhead] at x
    omega
  | move a q =>
    have x := bounds a
    simp only [Field.length, Field.size, overhead] at x
    cases q with
    | stop b _ =>
      have y := bounds b
      simp only [Field.size, overhead] at y ⊢
      omega
    | move b u =>
      have y := bounds b
      simp only [Field.length, Field.size, overhead] at y
      cases u with
      | stop c _ =>
        have z := bounds c
        simp only [Field.size, overhead] at z ⊢
        omega
      | move _ impossible => cases impossible

#print axioms Plan.refusal
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
