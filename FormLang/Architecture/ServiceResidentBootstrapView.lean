import FormLang.Architecture.ServiceResidentBootstrapGlobalTime
import FormLang.Architecture.ServiceResidentBootstrapTotal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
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
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)
/-- Model charge, not machine cycles. Startup (up to and including the
first packet CALL) uses CPU ticks from the pulse trace. Guest execution
uses the reference service charge, and idle calls are atomic steps. -/
def cost (q : List Pulse) (rows : List Row) (out : End) (xs : List Leg) :=
  ticks q + invoice rows out + (xs.map Leg.cost).sum

def afterRows (h : Header) (y v : S) (rows : List Row) :=
  let a := Sys.KResident.bank (Repeat.snapshot 15 0 (Sys.KResident.bank h.accounts)).accounts
  rows.foldl Circulate.follow (some ⟨true,machine y,Repeat.channels v,a⟩)

/-- Half-open charge intervals on the same run. In particular a launch
cut splits the literal pulse list, before its next CPU step. A turn cut
retains the preceding live port. The right endpoint uses the actual
wipe stores, reader wait, or returned NEXT state, as appropriate. -/
inductive View (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) (q : List Pulse) (rs : List Hardware.ServiceDma.Reply)
    (v : S) (h : Header) (b : Batch) (s : S) (j : Nat) (y : S) (f : Controller.Inputs)
    (rows : List Row) (out : End) (xs : List Leg) (dst : Result) : Nat → Prop where
  | launch {a tail u before more t} (split : q = a ++ .cpu :: tail)
      (run : Relay.execute x ie st d irq a = some (u,before))
      (cut : Relay.Cut ram x ie st d irq a u before t) (live : ¬Relay.Terminal u)
      (resume : Relay.run x ie st d irq (.cpu :: tail) u = some (.active v,more))
      (replies : before ++ more = rs) :
      View ram x ie st d irq q rs v h b s j y f rows out xs dst (ticks a)
  | row {i r m} (ix : rows[i]? = some r) (lt : m < r.price)
      (link : afterRows h y v (rows.take i) = some r.link)
      (cut : Circulate.Cut ram x h (f i) ie st d irq r m) :
      View ram x ie st d irq q rs v h b s j y f rows out xs dst
        (ticks q + (((rows.take i).map Row.price).sum + m))
  | tail {m} (lt : m < out.extra)
      (cut : Circulate.TailCut x ie st d irq (afterRows h y v rows) m out) :
      View ram x ie st d irq q rs v h b s j y f rows out xs dst
        (ticks q + ((rows.map Row.price).sum + m))
  | turn {i a m} (ix : xs[i]? = some a) (lt : m < a.cost)
      (past : Run ram x ie st d irq q v h b s j y f rows out (xs.take i) (.next a.start))
      (cut : Roundtrip.Cut ram x h f ie st d irq a.start a.rows m) :
      View ram x ie st d irq q rs v h b s j y f rows out xs dst
        (ticks q + invoice rows out + (((xs.take i).map Leg.cost).sum + m))
  | endAt (safe : Safe ram x h st d irq dst) :
      View ram x ie st d irq q rs v h b s j y f rows out xs dst (cost q rows out xs)

#print axioms cost
#print axioms afterRows
#print axioms View

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}

theorem Run.batch_cut (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) (rs : List Hardware.ServiceDma.Reply)
    {k : Nat} (lt : k < invoice rows out) :
    View ram x ie st d irq q rs v h b s j y f rows out xs dst (ticks q + k) := by
  rcases r.first.path.cut ie irq (Nat.le_of_lt lt) with
    ⟨i,row,m,ix,eq,small,link,_,_,slice⟩ | ⟨m,eq,_,cut⟩
  · rw [eq]
    rw [Nat.zero_add] at slice
    exact .row ix small link slice
  · rw [eq] at lt ⊢
    exact .tail (Nat.lt_of_add_lt_add_left lt) cut

#print axioms Run.batch_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
