import FormLang.Architecture.ServiceResidentRepeatSnapshot
import FormLang.Architecture.ServiceResidentRepeatWords

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
/-- Reconstruct only the finite bookkeeping view from the previous count,
cursor and bank. The actual input to the sweep is the pre-argument CPU
from the observed packet reader, never a reconstruction of RAM. -/
structure Played (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (i count : Nat)
    (bank : Bank) (y : S) (b : Batch) (f : Controller.Inputs) (r : Round) (last : XSt)
    (xs : List XSt) (control service : Nat) : Prop where
  valid : b.Valid h (snapshot i count bank)
  cursor : i < 16
  drain : Drain 16 64 i (maskFlag b.mask) r.hits r.last
  sequence : (play (snapshot i count bank) b).after.count = count + b.submitted.length
  metered : counter (machine y) ≤ count
  keep : Issue.Kept origin (machine y)
  path : Issue.Swept ram f h.nonce origin (machine y) r.hits r.last
    (play (snapshot i count bank) b).entries (play (snapshot i count bank) b).after.count
    (Sys.KResident.bank (play (snapshot i count bank) b).after.accounts) last xs control service

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt} {control service : Nat}

/-- Play any fully representable refill. The word and timer facts are
proved at admission below. Counter capacity is distinct from framing. -/
theorem play_loaded (read : Refill.Loaded ram origin h i count bank s u w b j y v)
    (keep : Issue.Kept origin (machine y)) (ticks : counter (machine s) ≤ count)
    (room : count + b.submitted.length < 2^64) (f : Controller.Inputs) :
    ∃ r last xs control service, Played ram origin h i count bank y b f r last xs control service := by
  let prior := snapshot i count bank
  obtain ⟨valid,rows,seq⟩ := read.playable (prior := prior) rfl rfl room
  have live : Controller.Live ram h.nonce prior.count (Sys.KResident.bank prior.accounts)
      ((play prior b).entries.map Entry.frame) (machine y) := by
    refine { rows with held := fun p lt => ?_ }
    exact (rows.held p lt).trans (account i count bank lt).symm
  have cursor : prior.cursor < 16 := read.start.cursor
  obtain ⟨cs,last,drain,_⟩ := Sys.KReady.Progress.seed_drain cursor (maskFlag b.mask)
  have order := (drain_play (b := b) cursor drain).2.2.1
  have metered : counter (machine y) ≤ prior.count := by rw [read.timer]; exact ticks
  obtain ⟨endAt,xs,control,service,p⟩ := Issue.sweep (play_history prior b) valid.room live
    metered read.active drain.1 drain.2 order f keep
  exact ⟨⟨cs,last⟩,endAt,xs,control,service,valid,cursor,drain,seq,metered,keep,p⟩

#print axioms Played
#print axioms play_loaded

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
