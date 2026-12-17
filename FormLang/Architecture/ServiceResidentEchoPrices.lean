import FormLang.Architecture.ServiceResidentEchoCharge

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem Charge.success {w st i xs j n} (a : Charge w st i xs j true xs n) :
    (if w = .nonce then n = 8*(j-i)+6*xs.length else
      ∃ late, late ≤ xs.length ∧ late ≤ j-i-xs.length ∧ n = 8*(j-i)+5*xs.length+3*late) := by
  induction xs generalizing i n with
  | nil => cases a; cases w <;> simp
  | cons x xs ih =>
    cases a with
    | move p t =>
      have r := t.range.2.2.1
      have u := ih t
      obtain ⟨lo, _, _, eq⟩ := span_bound p
      simp only [↓reduceIte] at eq r
      cases w <;> simp [Reader.poll, Reader.ticks, Transmit.pulse] at u ⊢
      · omega
      · obtain ⟨k, hk, hl, he⟩ := u
        unfold delay at eq
        split at eq
        · exact ⟨k+1, by omega⟩
        · exact ⟨k, by omega⟩

theorem Charge.failure {w st i xs j bs n} (a : Charge w st i xs j false bs n) :
    (if w = .nonce then 7 ≤ n ∧ n ≤ 8*(j-i)+6*bs.length+2 else
      4 ≤ n ∧ n ≤ 8*(j-i)+8*bs.length+3) := by
  induction xs generalizing i bs n with
  | nil => cases a
  | cons x xs ih =>
    cases a with
    | stop p =>
      cases w <;> simp [Reader.poll]
      · exact (inline_bound p).2.2
      · obtain ⟨_, _, d, b⟩ := span_bound p
        simp only [Bool.false_eq_true, ↓reduceIte] at b
        omega
    | move p t =>
      have r := t.range.2.2.1
      have u := ih t
      obtain ⟨lo, _, d, eq⟩ := span_bound p
      simp only [Bool.false_eq_true, ↓reduceIte] at eq r
      cases w <;> simp [Reader.poll, Reader.ticks, Transmit.pulse] at u ⊢ <;> omega

#print axioms Charge.success
#print axioms Charge.failure

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
