import FormLang.Architecture.ServiceResidentRelayDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

theorem packet_step {s : S} (a : Submit.Access s) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) :
    step x ie st d f (.active s) = (Submit.step st d s).map State.active := by
  rw [step, ite_eq_left (show packet s.pc from Or.inl a.location)]

#print axioms packet_step

theorem intake {st d n s u} (a : Submit.Trail st d n s u) (x : XSt) (ie : Bool)
    (f : Mask.Supply) : cpu x ie st d f n (.active s) = some (.active u) := by
  induction n generalizing s with
  | zero => rw [cpu, show s = u from a]
  | succ n ih =>
    obtain ⟨access, v, next, rest⟩ := a
    rw [cpu, packet_step access, next]
    exact ih rest

#print axioms intake

theorem end_step {s : S} (pc : s.pc = 0x11ec40) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) : step x ie st d f (.active s) = none := by
  rw [step, ite_eq_left (show packet s.pc from Or.inr pc), Submit.step,
    ite_eq_left (show Submit.stopped s.pc from Or.inr pc)]
  rfl

#print axioms end_step

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
