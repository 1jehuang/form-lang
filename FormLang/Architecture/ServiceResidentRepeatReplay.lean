import FormLang.Architecture.ServiceResidentRepeatExhaust
import FormLang.Architecture.ServiceResidentRepeatReorder
import FormLang.Architecture.ServiceResidentRepeatNonzero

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
/-- Here last is the *fault* CPU and xs contains only the selected
CPUs of entries that actually settled. The arithmetic oracle may have
more entries; their numbers and balances are not machine results. -/
structure Exhausted (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (i count : Nat)
    (bank : Bank) (y : S) (b : Batch) (f : Controller.Inputs) (r : Round) (last : XSt)
    (xs : List XSt) (control service : Nat) : Prop where
  full : 2^64 ≤ count + b.submitted.length
  drain : Drain 16 64 i (maskFlag b.mask) r.hits r.last
  keep : Issue.Kept origin (machine y)
  metered : counter (machine y) ≤ count
  path : Blocked ram origin f h.nonce count (Sys.KResident.bank (snapshot i count bank).accounts)
    (machine y) r.hits (play (snapshot i count bank) b).entries last xs control service

/-- Only a successful drain includes the final scheduler miss. -/
def Replay (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (i count : Nat)
    (bank : Bank) (y : S) (b : Batch) (f : Controller.Inputs) (r : Round) (last : XSt)
    (xs : List XSt) (control service : Nat) :=
  Played ram origin h i count bank y b f r last xs control service ∨
  Exhausted ram origin h i count bank y b f r last xs control service

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}

/-- The framed batch need not fit. Its first nonrepresentable number
stops execution; any earlier entries retain their charges. -/
theorem replay (read : Refill.Loaded ram origin h i count bank s u w b j y v)
    (keep : Issue.Kept origin (machine y)) (ticks : counter (machine s) ≤ count)
    (fit : count < 2^64) (f : Controller.Inputs) :
    ∃ r last xs control service, Replay ram origin h i count bank y b f r last xs control service := by
  by_cases room : count + b.submitted.length < 2^64
  · obtain ⟨r,z,xs,a,k,p⟩ := play_loaded read keep ticks room f
    exact ⟨r,z,xs,a,k,.inl p⟩
  · let prior := snapshot i count bank
    obtain ⟨live,seq,_⟩ := reorder read
    have full := Nat.ge_of_not_lt room
    obtain ⟨cs,last,drain,_⟩ := Sys.KReady.Progress.seed_drain read.start.cursor (maskFlag b.mask)
    have order := (drain_play (s := prior) (b := b) read.start.cursor drain).2.2.1
    obtain ⟨bad,xs,a,k,p⟩ := exhaust (play_history prior b) (by rw [seq]; exact full) fit
      live read.active drain.1 order f keep (zero read)
    exact ⟨⟨cs,last⟩,bad,xs,a,k,.inr ⟨full,drain,keep,read.timer.symm ▸ ticks,p⟩⟩

#print axioms Exhausted
#print axioms Replay
#print axioms replay

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
