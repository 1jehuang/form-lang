import FormLang.Architecture.ServiceResidentTransmitPollSites

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

variable {st : Status} {c : Core} {i : Nat}

theorem limit (w : Field) (t : Text c.base.m.mem) :
    At st 2 c w.beginPC i (attempted w c 0) w.poll i := by
  intro ax dx z
  have site := w.limit_at t
  refine ⟨ax,dx,z,?_⟩
  by_cases h : w = .epoch
  · subst w
    exact logStep site rfl (by decide) rfl trivial
      (logStep (Field.epoch.skip_at t) rfl (by decide) rfl trivial rfl)
  · simp only [ite_eq_right h, attempted] at site ⊢
    refine logStep site rfl (by cases w <;> decide) rfl trivial
      (logStep (w.skip_at t) rfl (by cases w <;> decide) rfl trivial ?_)
    cases w <;> rfl

private theorem branch (w : Field) (t : Text c.base.m.mem) (ax dx : Nat) (z : Bool) :
    Trail st 1 (point c (w.poll-9+3) i ax dx z)
      (point c (if z then 0x11e77c else w.poll) i ax dx z) := by
  refine logStep (w.empty_at t) rfl (by cases w <;> decide) rfl trivial ?_
  have taken : 0x11e77c = Enroll.jump (w.poll-9+3+6) true (w.poll-0x11e77c) := by
    cases w <;> decide
  cases z
  · cases w <;> rfl
  · change point c (Enroll.jump (w.poll-9+3+6) true (w.poll-0x11e77c)) i ax dx true = point c 0x11e77c i ax dx true
    rw [← taken]

theorem dec (w : Field) (t : Text c.base.m.mem) {n : Nat} (lt : n < 1000000) :
    At st 2 (attempted w c n) (w.poll-9) i (attempted w c (n+1))
      (if n+1 = 1000000 then 0x11e77c else w.poll) i := by
  have v : (1000000-n+2^32-1)%2^32 = 1000000-(n+1) := by omega
  have flag : (1000000-(n+1) == 0) = true ↔ n+1 = 1000000 := by
    rw [beq_iff_eq]; omega
  intro ax dx z
  have site := w.dec_at t
  refine ⟨ax,dx,1000000-(n+1) == 0,?_⟩
  by_cases h : w = .epoch
  · simp only [ite_eq_left h, attempted] at site ⊢
    refine logStep site rfl (by cases w <;> decide) rfl trivial ?_
    change Trail st 1 (point {c with di := (1000000-n+2^32-1)%2^32}
      (w.poll-9+3) i ax dx ((1000000-n+2^32-1)%2^32 == 0)) _
    simp only [v, ← flag]
    exact branch (c := {c with di := 1000000-(n+1)}) w t ax dx _
  · simp only [ite_eq_right h, attempted] at site ⊢
    refine logStep site rfl (by cases w <;> decide) rfl trivial ?_
    change Trail st 1 (point {c with cx := (1000000-n+2^32-1)%2^32}
      (w.poll-9+3) i ax dx ((1000000-n+2^32-1)%2^32 == 0)) _
    simp only [v, ← flag]
    exact branch (c := {c with cx := 1000000-(n+1)}) w t ax dx _

#print axioms limit
#print axioms dec

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
