import FormLang.Architecture.ServiceResidentAdvanceWindow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem ungraft {origin v st d u w i r out n z}
    (h : Refusal.Exchange origin v (graft i st u) (graft r d w) i r out n (.ack z))
    (arm : Refusal.Armed origin v) (ie : Bool) (irq : Mask.Supply) :
    Refusal.run origin ie u w irq n (Refusal.start v i r out) = some (.ack z) ∧
      Refusal.Terminal (.ack z) := by
  obtain ⟨path, stop⟩ := h.execute ie irq
  obtain ⟨_, _, ⟨_, cut⟩, _⟩ := h.cut arm path
  exact ⟨cut.replay u w irq (fun _ lo _ => (fresh lo).symm)
    (fun _ lo _ => (fresh lo).symm), stop⟩

#print axioms ungraft

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
