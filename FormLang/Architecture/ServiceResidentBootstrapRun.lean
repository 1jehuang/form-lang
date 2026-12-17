import FormLang.Architecture.ServiceResidentBootstrapSource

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
/-- Publications start with the packet batch at the first CALL, then
continue in wire order. A failed reply is still a publication. -/
def log (rows : List Row) (xs : List Leg) := rows.map Row.entry ++ records xs

/-- The first batch starts at serial zero; at most sixteen rows can be
published, so a full-serial exit here is impossible. Only a successful
drain can enter a later turn. Its bank is derived from the header, up to
agreement on every addressable account. -/
inductive Follow (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (f : Controller.Inputs)
    (st d : Status) (irq : Mask.Supply) (rows : List Row) :
    End → List Leg → Result → Prop where
  | drained {i cpu io account bank xs dst}
      (debit : History 0 (Sys.KResident.bank h.accounts) (rows.map Row.entry) rows.length account)
      (same : ∀ i, i < 16 → bank i = account i)
      (later : Session ram x h f st d irq ⟨i,rows.length,bank,cpu,io⟩ xs dst) :
      Follow ram x h f st d irq rows (.next i cpu io) xs dst
  | refused {t z} : Follow ram x h f st d irq rows
      (.refused (.post (.scrub t z))) [] (.exit false t z)

/-- From the observed first CALL, not a successful dispatch oracle.
One family of service inputs and the original status, byte and interrupt
tapes serve every row. These are projected steps and reference charges;
no guest reachability or physical interrupt delivery is asserted. -/
structure Run (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) (q : List Pulse) (v : S) (h : Header) (b : Batch) (s : S)
    (j : Nat) (y : S) (f : Controller.Inputs) (rows : List Row) (out : End)
    (xs : List Leg) (dst : Result) : Prop where
  src : Source ram x ie st d irq q v h b s j y
  first : BatchRun ram x h f 15 0 (Sys.KResident.bank h.accounts) s st d b j y v rows out
  rest : Follow ram x h f st d irq rows out xs dst

#print axioms log
#print axioms Follow
#print axioms Run

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
