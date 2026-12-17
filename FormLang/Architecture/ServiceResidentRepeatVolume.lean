import FormLang.Architecture.ServiceResidentRepeatReplay
import FormLang.Architecture.ServiceResidentRepeatPosition
import FormLang.Architecture.ServiceResidentRepeatGeometry
import FormLang.Architecture.ServiceResidentRepeatPost

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt} {control service : Nat}

private theorem sweepLength {ram f nonce last x cs es z xs ops a k}
    (p : Issue.Sweep ram f nonce last x cs es z xs ops a k) : xs.length = cs.length := by
  induction p with
  | idle => rfl
  | hit _ _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem Replay.volume (p : Replay ram origin h i count bank y b f r last xs control service)
    (read : Refill.Loaded ram origin h i count bank s u w b j y v) :
    xs.length = min b.submitted.length (2^64-1-count) ∧
    (xs.length = b.submitted.length ↔ count + b.submitted.length < 2^64) ∧
    (xs = [] ↔ count = 2^64-1) := by
  rw [← List.length_eq_zero_iff]
  rcases p with p | p
  · obtain ⟨c, cs, hits, _⟩ := head (r := r) read p.drain
    have len := p.post.2.2.2.1
    have settled := (sweepLength p.path.steps).trans len
    rw [hits, List.length_cons] at len
    have room : (play (snapshot i count bank) b).after.count < 2^64 := p.valid.room
    rw [p.sequence] at room
    omega
  · obtain ⟨pos, lt, _⟩ := p.path.position
    rw [(reorder read).2.2] at lt
    omega

#print axioms Replay.volume

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
