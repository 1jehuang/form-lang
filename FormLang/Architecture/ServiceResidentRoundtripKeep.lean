import FormLang.Architecture.ServiceResidentCirculate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip

open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)

theorem kept {n : Nat} {s t : S} (p : Credit (machine s) n) (m : Mask.Keeps s.base t.base) :
    Credit (machine t) n ∧ counter (machine t) = counter (machine s) := by
  have low : ∀ a, a < 0x101000 → (machine t).m.mem a = (machine s).m.mem a :=
    fun a _ => m a (by unfold Mask.Away; omega)
  have timer : counter (machine t) = counter (machine s) := m 0x117018 (by unfold Mask.Away; decide)
  exact ⟨⟨p.words.keep (fun a _ _ => m a (by unfold Mask.Away; omega)),
    p.object.keep low, p.literal.keep low, p.marker.keep (low _ (by decide)),
    (m 0x109000 (by unfold Mask.Away; decide)).trans p.inactive, timer.symm ▸ p.metered, p.fit⟩, timer⟩

#print axioms kept

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
