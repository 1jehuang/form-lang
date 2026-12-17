import FormLang.Architecture.ServiceResidentRejoinReceipt
import FormLang.Architecture.ServiceResidentRejoinDrain
import FormLang.Architecture.ServiceResidentRejoinBudget
import FormLang.Architecture.ServiceResidentRejoinFailure

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
open Sys.KReady.Progress (Call Drain maskFlag)
open Sys.KResident (History)
variable {ram : Bytes} {origin : XSt} {hdr : Sys.KResident.Header} {f : Controller.Inputs}
  {st d : ServicePilotWirePoll.Status} {i n k : Nat} {bank : Bank} {tail : List Entry}
  {row : Circulate.Row} {rows : List Circulate.Row} {dst : Circulate.End}

/-- What remains from the admitted batch. This is a schedule and pure
account history, not a witness that any later reply has been accepted. -/
structure Agenda (count : Nat) (funds : Bank) (items : List Entry) (cursor mask : Nat) : Prop where
  history : ∃ m u, History count funds items m u
  small : cursor < 16
  drain : ∃ cs last, Drain 16 64 cursor (maskFlag mask) cs last ∧
    items.map (fun a => a.frame.owner) = cs.map Call.owner

def Remaining (row : Circulate.Row) (tail : List Entry) :=
  Agenda row.entry.number row.report.after tail row.entry.frame.owner (Advance.remaining row.sel row.entry)

/-- The attempt belongs to this very suffix, even if the recorded
execution stopped with a failed exchange at this row. -/
def Scheduled (ram : Bytes) (origin : XSt) (hdr : Sys.KResident.Header) (f : Controller.Inputs)
    (st d : ServicePilotWirePoll.Status) (i : Nat) (row : Circulate.Row) : Prop :=
  ∃ bank tail, Circulate.Attempt ram origin hdr f st d i bank tail row ∧ Remaining row tail

#print axioms Agenda
#print axioms Scheduled

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
