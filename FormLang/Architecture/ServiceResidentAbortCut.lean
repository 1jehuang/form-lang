import FormLang.Architecture.ServiceResidentAbortBank
import FormLang.Architecture.ServiceResidentAbortFlag
import FormLang.Architecture.ServiceResidentAbortStack
import FormLang.Architecture.ServiceResidentBoundary
import FormLang.Architecture.ServiceResidentExit

/-! The chronologically first refused ticket has a physical publication
cut. Only the preceding probes, services and the selected delivery belong
to it. A normal turn supplies witnesses, not a premise that the controller
advances the failed owner's mask, probes again, sends NEXT or reads a stop. -/
namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs Live Measured Through Delivery publish)
open Sys.KReady.Progress (Round)
open ServicePilotRecurring (counter)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {bad : Bytes}

/-- From a reachable online boundary y, the counted slice ends on the
actual published state v. All history, including previous turns, starts
at the initial bank. The pending rows are exactly the unserved suffix. -/
structure Cut (ram : BootByteWalk.Bytes) (x : XSt) (f : Inputs) (h : Header)
    (es : List Entry) (y : XSt) (b : Batch) (pre : List Entry) (e : Entry)
    (post : List Entry) (v : XSt) : Prop where
  path : ∃ cs w j m c u n before after z,
    cs.length = pre.length ∧
    Through ram f h.nonce (e::post) (Controller.intake y b) cs pre w j ∧
    Scheduler.Mapped (Scheduler.spill .probe w) ∧ Scheduler.Pick w u m c ∧
    c.owner = e.frame.owner ∧
    Delivery ram f h.nonce n before after (post.map Entry.frame) u e z (billed e) ∧
    j = (pre.map billed).sum ∧ v = publish z e.frame.owner
  clean : Controller.Sanitized ram e (post.map Entry.frame) v
  record : Publish.record v e.frame.owner e.response = e.bytes h.nonce
  ticket : Publish.ack v e.frame.owner = e.ack h.nonce
  ledger : ∃ t, History 0 (bank h.accounts) (es ++ (pre ++ [e])) e.number t ∧
    Live ram h.nonce e.number t (post.map Entry.frame) v ∧ e.post = t e.frame.owner
  meter : Measured y (pre ++ [e]) v ((pre ++ [e]).map billed).sum
  saved : Prologue.Saved x v
  selector : v.r 14 = seed h.enabled b.mask

/-- This state exists before even the first receipt byte can fail. -/
theorem published (p : Online ram x f h input output bs rs es s y k) (ok : Batch.Valid h s b)
    (atEntry : (play s b).entries = pre ++ e::post) :
    ∃ v, Cut ram x f h es y b pre e post v := by
  obtain ⟨_,_,_,run,_⟩ := p.extend ok
  obtain ⟨cs,c,_,w,u,z,m,n,before,after,j,l,_,_,_,_,len,prior,mp,pick,idx,d,_,_,_,_,ack,meter⟩ :=
    run.path.steps.at_entry atEntry
  obtain ⟨loaded,_,count⟩ := Controller.load ok run.cursor run.before run.table
  have bound : counter (Controller.intake y b) ≤ (Controller.intake y b).m.mem 0x11b400 := by
    rw [count,loaded.seq]; exact p.state.2.2.2.2.2
  obtain ⟨clean,price⟩ := ServiceResident.through prior (p.vacant.stage.intake ok run.cursor run.before)
  have cost := (delivery_price d).1
  subst l
  have table := pick.after
  rw [idx] at table
  have live := (d.atAck table pick.mask).1
  obtain ⟨t,hist,balance⟩ := (Traffic.publication_history atEntry).2
  have held := bankAt prior pick d loaded.held hist
  have start := intake run p.close.saved
  have saved := delivery d (picked pick (through prior start))
  refine ⟨publish z e.frame.owner,⟨cs,w,j,m,c,u,n,before,after,z,len,prior,mp,pick,idx,d,price,rfl⟩,
    d.sanitized (clean.transport pick.frame),ack.reply,ack.ticket,
    ⟨t,p.close.wire.history.append hist,⟨live.sp,live.ready,held,live.pending,live.seq,live.boot,live.fresh⟩,
      balance⟩,?_,saved,flag ok prior pick d⟩
  rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,← price]
  exact (meter bound).pre count

theorem cut (p : Online ram x f h input output bs rs es s y k) (ok : Batch.Valid h s b)
    (atEntry : (play s b).entries = pre ++ e::post) (_refused : Traffic.Refused h s b pre e bad) :
    ∃ v, Cut ram x f h es y b pre e post v := published p ok atEntry

/-- Per-owner payment is visible in the physical row before erasure.
The selected decision can also be a zero-charge rejection. -/
theorem Cut.rows (a : Cut ram x f h es y b pre e post v) (i : Nat) (hi : i < 16) :
    let row := Admission.account Admission.bankLayout v i
    let seen := owned i (es ++ (pre ++ [e]))
    row.fuel + (seen.map Entry.charge).sum = (bank h.accounts i).fuel ∧
    row.epoch = (bank h.accounts i).epoch + (seen.map fun t => Sys.KServiceLedger.tickets t.response).sum := by
  obtain ⟨t,hist,live,_⟩ := a.ledger
  dsimp only
  rw [live.held i hi]
  exact hist.accounting i

#print axioms published
#print axioms cut
#print axioms Cut.rows
end FormLang.Architecture.ServiceResident.Abort
