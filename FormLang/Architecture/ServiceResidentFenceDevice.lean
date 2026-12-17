import FormLang.Architecture.ServiceResidentFenceRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
open Hardware.ServiceDma

theorem Alike.traffic {m n : BootByteWalk.Bytes} (a : Alike m n)
    (rs : List (Request reserved)) :
    Alike (run rs m).1 (run rs n).1 ∧ (run rs n).2 = (run rs m).2 ∧
    ∀ p, reserved p → (run rs n).1 p = n p := by
  obtain ⟨outside, replies⟩ := run_agree (m := n) (m' := m) rs a
  exact ⟨outside, replies, preserved (protectedByte := reserved) ⟨rs, rfl⟩⟩

theorem Alike.same {m n z : BootByteWalk.Bytes} (a : Alike m n) (b : Alike m z) : Alike n z :=
  fun p off => (b p off).trans (a p off).symm

#print axioms Alike.traffic
#print axioms Alike.same

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
