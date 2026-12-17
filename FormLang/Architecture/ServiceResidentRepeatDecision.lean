import FormLang.Architecture.ServiceResidentRepeatFirst
import FormLang.Architecture.ServiceResidentRepeatClock
import FormLang.Architecture.ServiceResidentRepeatOccurrences
import FormLang.Architecture.ServiceResidentRepeatReturned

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
/-- The seventeen owner-guard instructions belong to the selector route.
Do not count them a second time in the packet and admission tail. -/
def toll (sel : XSt) (e : Entry) := Packet.charge e.frame + Issue.ticks sel e

/-- What is reached on the actual clock *after* the flag clear. A ready
decision identifies the very same admission CPU used by the ensuing
service (including a zero-work rejection or cancellation). A serial
failure instead runs to OUT with the packet still pending at return. -/
inductive Decision (ram : BootByteWalk.Bytes) (origin : XSt) (f : Controller.Inputs)
    (nonce i count : Nat) (bank : Bank) (v : S) (sel : XSt) (e : Entry) (last : XSt)
    (xs : List XSt) (u w : Status) : Nat → Phase → Prop where
  | ready {before after fs y a b j} :
      xs.head? = some sel → count < 2^64-1 → Within sel e →
      (∀ q, q < 16 → before q = bank q) →
      Issue.Settled ram f nonce count before after fs sel e y a b j →
      Decision ram origin f nonce i count bank v sel e last xs u w (toll sel e)
        (.issue (channels v) ⟨Issue.target (Issue.choice sel e),a⟩)
  | exhausted {tail t} :
      xs = [] → count = 2^64-1 →
      Overflow ram origin nonce (Sys.KResident.bank (snapshot i count bank).accounts) e tail sel last →
      Refusal.Recovery origin last u w v.reads v.rx v.sent t →
      Admission.Holds bank (machine t) → Controller.CleanStage (machine t) →
      Decision ram origin f nonce i count bank v sel e last xs u w 20536
        (.failed (.post (.scrub t (Done.last t false))))

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt} {control service : Nat}

private theorem slot {α : Type} {l : List α} {x} (h : l.head? = some x) :
    l[0]? = some x ∧ 0 < l.length := by
  cases l with
  | nil => contradiction
  | cons => exact ⟨h,Nat.zero_lt_succ _⟩

theorem Replay.decide (p : Replay ram origin h i count bank y b f r last xs control service)
    (read : Refill.Loaded ram origin h i count bank s u w b j y v) :
    ∃ c e sel n t, r.hits.head? = some c ∧ (play (snapshot i count bank) b).entries.head? = some e ∧
      c.owner = e.frame.owner ∧ c.owner ∈ Sys.KResident.owners h.enabled ∧
      1 ≤ c.probes ∧ c.probes ≤ 16 ∧ c.owner = (i+c.probes)%16 ∧ e.number = count+1 ∧
      Scheduler.Pick (machine y) sel b.mask c ∧ Decision ram origin f h.nonce i count bank v sel e last xs u w n t := by
  obtain ⟨c,cs,e,sel,hits,_,owner,lo,hi,who,row,idx,num,pick,_,either⟩ := p.first read
  have next : r.hits.head? = some c := by rw [hits]; rfl
  rcases either with ⟨head,lt,_,_⟩ | ⟨empty,top,tail,overflow⟩
  · obtain ⟨x,same,credit,occur⟩ := p.atIndex read (slot row).1 (slot head).2
    cases Option.some.inj (same.symm.trans (slot head).1)
    obtain ⟨m,_,_,_,_,_,_,_,_,_,paid,_⟩ := occur
    obtain ⟨_,_,delivery⟩ := paid.projected
    have eq : m = count := Nat.succ.inj (delivery.number.symm.trans num)
    subst m
    exact ⟨c,e,sel,_,_,next,row,idx,owner,lo,hi,who,num,pick, .ready head lt credit (fun q l => (delivery.before.held q l).symm.trans
      ((read.rows.transport pick.frame).held q l)) paid⟩
  · obtain ⟨_,recov,_,_,_,held,clean,_⟩ := overflow.returned u w v.reads v.rx v.sent
    exact ⟨c,e,sel,_,_,next,row,idx,owner,lo,hi,who,num,pick, .exhausted empty top overflow recov (fun q l =>
      (held q l).trans (account i count bank l)) clean⟩

#print axioms toll
#print axioms Decision
#print axioms Replay.decide

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
