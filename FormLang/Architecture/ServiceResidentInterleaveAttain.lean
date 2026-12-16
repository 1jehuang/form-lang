import FormLang.Architecture.ServiceResidentInterleaveLimit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- In the fixed 64-bit resident projection, a terminal mixed schedule exists
exactly when a CPU-only run reaches a terminal state. -/
theorem attainable {ram cpu plan x ie st d f} (boot : Startup.Run ram cpu plan x) :
    (∃ q u rs, execute x ie st d f q = some (u,rs) ∧ Terminal u) ↔
    (∃ k t, launch x ie st d f k = some t ∧ Terminal t) := by
  constructor
  · rintro ⟨q,u,rs,path,done⟩
    obtain ⟨v,c⟩ := Bus.cut boot path
    exact ⟨ticks q,v,c.path,(terminal _ _).mp (c.state ▸ done)⟩
  · rintro ⟨k,t,path,done⟩
    have count : ticks (List.replicate k .cpu) = k := by
      clear path
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, ticks, ih]
    have run := Bus.factor boot ie st d f (List.replicate k .cpu)
    rw [count,path,Option.map_some] at run
    exact ⟨_,_,_,run,(terminal _ _).mpr done⟩

#print axioms attainable
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
