import FormLang.Architecture.ServiceResidentOuter

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- First-ready startup price in the fixed 64-bit resident projection only.
This makes no hardware timing or C reachability claim. -/
theorem clock {ram x f d j ops h bs t u n}
    (s : Scheduled ram x f (fun _ => 0x21) d j ops .stopped h bs t u n) :
    ∃ v, Enroll.Fabric.Paid ram x f (fun _ => 0x21) d j h bs t u n v ∧
      Enroll.price v.reads h = 1960 + 234*h.accounts.length := by
  obtain ⟨v, paid, _⟩ := s.mixed rfl
  refine ⟨v, paid, paid.start.latency.2.2.mpr ?_⟩
  rcases s.selected with ⟨_, _, bad⟩ | ⟨w, _, started, _, _, walk⟩
  · cases bad.refused
  rw [(paid.start.unique started).2]
  rw [← Enroll.startup started.valid] at walk
  obtain ⟨hello, nonce⟩ := Nonce.now h.nonce
  exact (walk.unique ((hello.append nonce).append (Enroll.immediate started.valid))).1

#print axioms clock

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
