import FormLang.Architecture.ServiceResidentRefusalLive

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

/-- Terminal runs of the published 64-bit resident projection characterize issued exchanges. -/
theorem observed {origin ram f nonce x e v bank fs st d i r out n z}
    (a : Anchor origin x) (s : Transmit.Source ram f nonce x e v bank fs)
    (ie : Bool) (irq : Mask.Supply) :
    (run origin ie st d irq n (start v i r out) = some z ∧ Terminal z) ↔
      Exchange origin v st d i r out n z := by
  constructor
  · rintro ⟨path, stop⟩
    obtain ⟨k, u, issued⟩ := exchange a s st d i r out
    obtain ⟨exec, done⟩ := issued.execute ie irq
    have hk := (Refusal.first path stop k).2.1.mp ⟨u, exec, done⟩
    subst k
    have hu := Option.some.inj (exec.symm.trans path)
    subst u
    exact issued
  · exact fun issued => issued.execute ie irq

#print axioms observed

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
