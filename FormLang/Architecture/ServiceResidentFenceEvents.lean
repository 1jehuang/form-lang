import FormLang.Architecture.ServiceResidentFenceBaseline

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

variable {ram : BootByteWalk.Bytes} {q : List Pulse}

/-- Device observations only, with no CPU continuation required. -/
theorem continued {m : BootByteWalk.Bytes} (a : Alike (baseline ram q).1 m)
    (zs : List (Request reserved)) :
    Alike (run (requests q ++ zs) ram).1 (run zs m).1 ∧
    (baseline ram q).2 ++ (run zs m).2 = (run (requests q ++ zs) ram).2 ∧
    ∀ p, reserved p → (run zs m).1 p = m p := by
  have append (rs : List (Request reserved)) (n : BootByteWalk.Bytes) :
      run (rs ++ zs) n = ((run zs (run rs n).1).1, (run rs n).2 ++ (run zs (run rs n).1).2) := by
    induction rs generalizing n with
    | nil => rfl
    | cons r rs ih => simp only [List.cons_append, run, ih]
  obtain ⟨outside, replies, fixed⟩ := a.traffic zs
  rw [append]
  exact ⟨outside, congrArg ((baseline ram q).2 ++ ·) replies, fixed⟩

#print axioms continued

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
