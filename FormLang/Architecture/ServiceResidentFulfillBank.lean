import FormLang.Architecture.ServiceResidentFulfillSupply

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)

variable {i n : Nat} {u : Sys.KResident.State} {b : Batch} {h : Header}

/-- Replay depends only on the sixteen resident slots of the fixed 64-bit projection. -/
theorem replay {a : Bank} (idx : i = u.cursor) (ct : n = u.count)
    (same : ∀ l, l < 16 → a l = bank u.accounts l) (ok : b.Valid h u) :
    (play (Repeat.snapshot i n a) b).entries = (play u b).entries := by
  subst i n
  let s := Repeat.snapshot u.cursor u.count a
  obtain ⟨_, hist, _⟩ := Roundtrip.rebase (z := bank s.accounts)
    (Sys.KResident.play_history u b) (fun _ mem => (ok.channel mem).1)
    (fun l lt => (same l lt).symm.trans (Repeat.account _ _ a lt).symm)
  refine (Bootstrap.same_history (Sys.KResident.play_history s b) hist ?_).1
  rw [Sys.KResident.play_frames, Sys.KResident.play_frames]
  rfl

#print axioms replay

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
