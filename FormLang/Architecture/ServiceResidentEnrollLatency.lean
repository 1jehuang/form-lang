import FormLang.Architecture.ServiceResidentEnrollOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- In the 64-bit resident projection, each extra status sample costs eight steps. -/
theorem Started.latency {ram x st d h v} (a : Started ram x st d h v) :
    30 + 16*h.accounts.length ≤ v.reads ∧
    price v.reads h = 1960 + 234*h.accounts.length + 8*(v.reads - (30 + 16*h.accounts.length)) ∧
    (price v.reads h = 1960 + 234*h.accounts.length ↔ v.reads = 30 + 16*h.accounts.length) := by
  have lower := a.minimum
  unfold price at lower ⊢
  omega

/-- At a fixed header the projected clock determines the sample count. -/
theorem Started.same_clock {ram x st d h v mem y status data w}
    (a : Started ram x st d h v) (b : Started mem y status data h w) :
    price v.reads h = price w.reads h ↔ v.reads = w.reads := by
  obtain ⟨ha, ea, _⟩ := a.latency
  obtain ⟨hb, eb, _⟩ := b.latency
  rw [ea, eb]
  omega

#print axioms Started.latency
#print axioms Started.same_clock

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
