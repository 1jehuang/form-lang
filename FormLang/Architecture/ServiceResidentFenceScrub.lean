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

private theorem off_written {p : Nat} (off : ¬ reserved p) : ¬ Written p := by
  unfold reserved at off
  unfold Written Scanned
  omega

theorem partial_wipe (s : S) (k : Nat) :
    Alike (bytes (machine s)) (partialWipe resident (bytes (machine s)) k) :=
  fun p off => (prefix_bounds Return.wipeCode _ k).2 p (off_written off)

theorem wiped {ok : Bool} (s : S) :
    Alike (bytes (machine s)) (Scrub.ram (bytes (machine s)) (Done.last s ok).stores) := by
  intro p off
  simp only [Done.last, Scrub.final, Scrub.result, Scrub.ram]
  rw [List.reverse_reverse, ← wipe, ServiceResidentWipe.exact Return.wipeCode, ite_eq_right (off_written off)]

#print axioms partial_wipe
#print axioms wiped

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
