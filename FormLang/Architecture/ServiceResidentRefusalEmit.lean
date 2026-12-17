import FormLang.Architecture.ServiceResidentRefusalRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem emit {st n s t} (h : Transmit.Trail st n s t)
    (x : XSt) (ie : Bool) (d : Status) (f : Mask.Supply) (r : Nat) :
    run x ie st d f n (send r s) = some (send r t) := by
  induction n generalizing s with
  | zero => rw [run, show s = t from h]
  | succ n ih =>
    obtain ⟨_, u, hu, tail⟩ := h
    have live : ¬ Transmit.exit s.pc := by
      intro out
      rw [Transmit.step, ite_eq_left out] at hu
      contradiction
    have src : send r s = State.send r s := by
      rw [send, ite_eq_right (fun e => live (.inl e)), ite_eq_right (fun e => live (.inr e))]
    rw [run, src, step, hu]
    exact ih tail

#print axioms emit

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
