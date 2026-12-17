import FormLang.Architecture.ServiceResidentRefusalRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem read {st d n s t} (h : Echo.Trail st d n s t) (x : XSt) (ie : Bool) (f : Mask.Supply) :
    run x ie st d f n (ack s) = some (ack t) := by
  induction n generalizing s with
  | zero => exact congrArg (some ∘ ack) (show s = t from h)
  | succ n ih =>
    obtain ⟨_, u, hu, tail⟩ := h
    have live : s.pc ≠ 0x11e77c := by
      intro failed
      simp [Echo.step, failed, Echo.exit] at hu
    have first : ack s = .ack s := by simp [ack, live]
    rw [run, first, step, hu]
    exact ih tail

#print axioms read

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
