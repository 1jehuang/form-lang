import FormLang.Architecture.ServiceResidentIssueSweep
import FormLang.Architecture.ServiceResidentLoop

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Sys.KReady.Progress (Drain drain_play maskFlag)
open Controller (Live intake load Measured receipts Terminal)

/-- One intake on the CPU returned by the previous batch. -/
structure Turn (ram : Bytes) (f : Controller.Inputs) (h : Header) (origin : XSt)
    (s : State) (x : XSt) (b : Batch) (r : Round) (y : XSt) (xs : List XSt) (a k : Nat) : Prop where
  valid : Batch.Valid h s b
  cursor : s.cursor < 16
  before : Live ram h.nonce s.count (bank s.accounts) [] x
  table : Scheduler.Table x (Sys.Kernel.rec s.cursor) 0
  drain : Drain 16 64 s.cursor (maskFlag b.mask) r.hits r.last
  path : Swept ram f h.nonce origin (intake x b) r.hits r.last (play s b).entries
    (play s b).after.count (bank (play s b).after.accounts) y xs a k

/-- The two sums count disjoint slices. FIFO operations are projected events,
not additional priced instructions. Each hit retains the CPU after its guard. -/
inductive Trace (ram : Bytes) (f : Controller.Inputs) (h : Header) (origin : XSt) :
    State → XSt → List Batch → List Round → List Entry → XSt → List XSt →
      List Traffic.Op → Nat → Nat → Prop where
  | stop {s : State} {x : XSt} : Live ram h.nonce s.count (bank s.accounts) [] x →
      Scheduler.Table x (Sys.Kernel.rec s.cursor) 0 →
      Trace ram f h origin s x [] [] [] x [] (.idle 0 :: .rx 0 :: Traffic.send (Publish.doneBytes x)) 0 0
  | turn {s x b r y xs a j bs rs es z ys ops c k} :
      Turn ram f h origin s x b r y xs a j →
      Trace ram f h origin (play s b).after y bs rs es z ys ops c k →
      Trace ram f h origin s x (b::bs) (r::rs) ((play s b).entries ++ es) z (xs++ys)
        (Traffic.intake b ++ receipts h.nonce (play s b).after.count (play s b).entries ++ ops)
        (a+c) (j+k)

structure Drained (ram : Bytes) (f : Controller.Inputs) (h : Header) (origin : XSt)
    (s : State) (x : XSt) (bs : List Batch) (rs : List Round) (es : List Entry)
    (u : State) (z : XSt) (xs : List XSt) (a k : Nat) : Prop where
  steps : Trace ram f h origin s x bs rs es z xs (Traffic.rounds h s bs) a k
  live : Live ram h.nonce u.count (bank u.accounts) [] z
  table : Scheduler.Table z (Sys.Kernel.rec u.cursor) 0
  kept : Kept origin z
  measure : Measured x es z k
  count : counter z ≤ u.count
  terminal : Terminal z

/-- The first sweep starts on the loaded CPU, with no extra intake. -/
structure Completion (ram : Bytes) (f : Controller.Inputs) (h : Header) (origin x : XSt)
    (b : Batch) (bs : List Batch) (es : List Entry) (u : State) (z : XSt)
    (rs : List Round) (xs : List XSt) (a k : Nat) : Prop where
  rounds : Rounds (Sys.Kernel.rec 15) ((b::bs).map Batch.mask) rs (Sys.Kernel.rec u.cursor)
  path : ∃ r more y us vs front back j l tail,
    rs = r::more ∧ es = (play h.start b).entries ++ tail ∧ xs = us++vs ∧ a = front+back ∧ k = j+l ∧
    Swept ram f h.nonce origin x r.hits r.last (play h.start b).entries
      (play h.start b).after.count (bank (play h.start b).after.accounts) y us front j ∧
    Drained ram f h origin (play h.start b).after y bs more tail u z vs back l
  live : Live ram h.nonce u.count (bank u.accounts) [] z
  kept : Kept origin z
  measure : Measured x es z k
  terminal : Terminal z

#print axioms Trace
#print axioms Completion

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
