import FormLang.Architecture.ServiceResidentFabricLimit
import FormLang.Architecture.ServiceResidentEnrollLatency

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- Any successful handoff has the same projected CPU cost, regardless of
interleaved device actions. This is not a hardware cycle bound. -/
theorem latency {ram x st d h v ie q s rs} (a : Started ram x st d h v)
    (l : Limit x ie st d (price v.reads h) (.header v))
    (run : execute x ie st d q = some (.header s,rs)) (pc : s.pc = 0x11e428) :
    s.reads = v.reads ∧
    ticks q = 1960 + 234*h.accounts.length + 8*(s.reads - (30 + 16*h.accounts.length)) ∧
    (ticks q = 1960 + 234*h.accounts.length ↔ s.reads = 30 + 16*h.accounts.length) ∧
    ticks q ≤ 2288003416 := by
  have time := (l.first q).mp ⟨_, _, run, pc⟩
  have state := (Prod.mk.inj (Option.some.inj (run.symm.trans (l.finish q time)))).1
  have samples : s.reads = v.reads := congrArg reads state
  rw [samples, time]
  exact ⟨rfl, a.latency.2.1, a.latency.2.2, a.maximum⟩

#print axioms latency
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
