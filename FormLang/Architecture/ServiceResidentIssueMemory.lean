import FormLang.Architecture.ServiceResidentIssueSequence
import FormLang.Architecture.ServiceResidentPacketCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)

/-- Memory at every defined admission cut in the fixed 64-bit resident projection. -/
theorem Execution.prefix_memory {x e y w z} (a : Execution x e y w) (g : Gate.Accepted z x e.frame.owner)
    {k v} (p : drive k (Gate.entry z) = some v) :
    (k < 17 → v.cpu.m.mem = z.m.mem) ∧
    (17 ≤ k → ∀ b, Away e.frame.owner b → v.cpu.m.mem b = x.m.mem b) := by
  by_cases h : 17 + Packet.charge e.frame ≤ k
  · rw [← Nat.add_sub_of_le h] at p
    exact ⟨by omega, fun _ => a.keep g p⟩
  have r := a.parsed.result
  have q : Packet.drive k (Gate.entry z) = some v := by
    apply (r.prefix_run g k v).mpr
    rcases (prefix_run a.parsed g k v).mp p with pre | ⟨lo, _, run⟩ | ⟨late, _⟩
    · exact .inl pre
    · exact .inr ⟨lo, run⟩
    · exact (h late).elim
  have m := r.memory g q
  exact ⟨fun lt => m.trans (ite_eq_left lt),
    fun le b _ => congrFun (m.trans (ite_eq_right (Nat.not_lt_of_le le))) b⟩

#print axioms Execution.prefix_memory

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
