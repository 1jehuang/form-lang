import FormLang.Architecture.ServiceResidentRepeatExecute
import FormLang.Architecture.ServiceResidentRepeatSchedule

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
/-- A witness for the first transition and for the separate accounting
of the playable batch prefix. Only the first decision is on 'drive'. -/
structure Visit where
  call : Call
  entry : Entry
  sel : XSt
  ticks : Nat
  finish : Phase
  round : Round
  last : XSt
  slots : List XSt
  control : Nat
  service : Nat

def Visit.scan (o : Visit) := 40 + 16*o.call.probes
def Visit.span (o : Visit) := o.scan + o.ticks

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs}

/-- Tie the post-CALL selector, the selected ledger position and the
terminal decision to a single live read, also on a partial replay. -/
structure Leg (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (i count : Nat)
    (bank : Bank) (s : S) (u w : Status) (b : Batch) (j : Nat) (y v : S)
    (f : Controller.Inputs) (o : Visit) : Prop where
  loaded : Refill.Loaded ram origin h i count bank s u w b j y v
  played : Replay ram origin h i count bank y b f o.round o.last o.slots o.control o.service
  first : o.round.hits.head? = some o.call
  row : (play (snapshot i count bank) b).entries.head? = some o.entry
  index : o.call.owner = o.entry.frame.owner
  enabled : o.call.owner ∈ Sys.KResident.owners h.enabled
  lo : 1 ≤ o.call.probes
  hi : o.call.probes ≤ 16
  next : o.call.owner = (i+o.call.probes)%16
  number : o.entry.number = count+1
  pick : Scheduler.Pick (machine y) o.sel b.mask o.call
  decision : Decision ram origin f h.nonce i count bank v o.sel o.entry o.last o.slots u w o.ticks o.finish

/-- Number exhaustion is an output of this construction, not an excluded input. -/
theorem leg (read : Refill.Loaded ram origin h i count bank s u w b j y v) (keep : Issue.Kept origin (machine y))
    (ticks : counter (machine s) ≤ count) (fit : count < 2^64) (f : Controller.Inputs) :
    ∃ o, Leg ram origin h i count bank s u w b j y v f o := by
  obtain ⟨r,last,xs,control,service,p⟩ := replay read keep ticks fit f
  obtain ⟨c,e,sel,n,t,hc,he,i,ok,lo,hi,next,num,pick,d⟩ := p.decide read
  exact ⟨⟨c,e,sel,n,t,r,last,xs,control,service⟩,read,p,hc,he,i,ok,lo,hi,next,num,pick,d⟩

theorem Leg.execute {ram origin h i count bank s u w b j y v f o} (a : Leg ram origin h i count bank s u w b j y v f o) (ie : Bool)
    (u' w' : Status) (irq : Mask.Supply) :
    drive origin ie u' w' irq o.span (enter v) = some o.finish ∧ Final o.finish := by
  obtain ⟨trail,stop⟩ := a.decision.execute ie u' w' irq
  exact ⟨link (locate a.loaded a.pick ie u' w' irq) trail,stop⟩

#print axioms Visit.scan
#print axioms Visit.span
#print axioms leg
#print axioms Leg.execute

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
