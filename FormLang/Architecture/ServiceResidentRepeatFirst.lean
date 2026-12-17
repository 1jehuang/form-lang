import FormLang.Architecture.ServiceResidentRepeatReplay
import FormLang.Architecture.ServiceResidentRepeatArmed
import FormLang.Architecture.ServiceResidentRepeatSelected
import FormLang.Architecture.ServiceResidentRepeatInterrupted
import FormLang.Architecture.ServiceResidentRepeatGeometry
import FormLang.Architecture.ServiceResidentRepeatUnique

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
open Sys.KReady.Progress (maskOrder)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt} {control service : Nat}

private theorem numbered {e : Entry} {sel : XSt} (atSlot : Issue.At ram f h.nonce sel e)
    (seq : sel.m.mem 0x11b400 = count) : e.number = count+1 ∧ count < 2^64-1 := by
  obtain ⟨n,_,_,_,_,_,delivery⟩ := atSlot.1.served
  have num := delivery.before.seq.symm.trans seq
  have a := delivery.number
  have b := delivery.limit
  omega

/-- The first charged hit, or the first refused slot if no number is
left, is selected by the *actual* returned CALL state. The route covers
all strict instruction cuts and excludes the three already-paid steps. -/
theorem Replay.first (p : Replay ram origin h i count bank y b f r last xs control service)
    (read : Refill.Loaded ram origin h i count bank s u w b j y v) :
    ∃ c cs e sel,
      r.hits = c :: cs ∧ maskOrder i b.mask = c.owner :: cs.map Call.owner ∧
      c.owner ∈ Sys.KResident.owners h.enabled ∧ 1 ≤ c.probes ∧ c.probes ≤ 16 ∧
      c.owner = (i+c.probes)%16 ∧ (play (snapshot i count bank) b).entries.head? = some e ∧
      c.owner = e.frame.owner ∧ e.number = count+1 ∧
      Scheduler.Pick (machine y) sel b.mask c ∧
      Advance.Route (40+16*c.probes) (.native 0 (Submit.translated (machine y) (machine v)))
        (.gate (Packet.entry sel)) ∧
      ((xs.head? = some sel ∧ count < 2^64-1 ∧ Issue.At ram f h.nonce sel e ∧
        ∃ q, Packet.Trail c.owner 2 (Packet.entry sel) ⟨0x11e5bb,q⟩ ∧ q.m.mem = sel.m.mem) ∨
       (xs = [] ∧ count = 2^64-1 ∧ ∃ tail, Overflow ram origin h.nonce
         (Sys.KResident.bank (snapshot i count bank).accounts) e tail sel last)) := by
  have drain : Drain 16 64 i (maskFlag b.mask) r.hits r.last := p.elim Played.drain Exhausted.drain
  obtain ⟨c,cs,hits,order,member,lo,hi,who⟩ := head read drain
  have first : ∃ e sel, (play (snapshot i count bank) b).entries.head? = some e ∧
      Scheduler.Pick (machine y) sel b.mask c ∧ c.owner = e.frame.owner ∧
      ((xs.head? = some sel ∧ Issue.At ram f h.nonce sel e ∧ count < 2^64-1) ∨
       (xs = [] ∧ count = 2^64-1 ∧ ∃ tail, Overflow ram origin h.nonce
         (Sys.KResident.bank (snapshot i count bank).accounts) e tail sel last)) := by
    cases p with
    | inl all =>
      obtain ⟨e,sel,row,slot,pick,idx,live⟩ := issued all.path.steps hits read.rows.sp read.active.mask
      exact ⟨e,sel,row,pick,idx,.inl ⟨slot,live,(numbered live (read.rows.transport pick.frame).seq).2⟩⟩
    | inr limited => exact limited.path.selected hits read.rows.sp read.active.mask
  obtain ⟨e,sel,row,pick,idx,either⟩ := first
  refine ⟨c,cs,e,sel,hits,order,member,lo,hi,who,row,idx,?_,pick,(native read pick).2,?_⟩
  · rcases either with ⟨_,ok,_⟩ | ⟨_,top,_,failure⟩
    · exact (numbered ok (read.rows.transport pick.frame).seq).1
    · rw [top, failure.wrapped]
  · rcases either with ⟨slot,ok,lt⟩ | fail
    · obtain ⟨q,trail,_,mem,_⟩ := serial (i := c.owner) (armed read pick)
        (read.rows.transport pick.frame).seq (by omega)
      rw [ite_eq_right (Nat.ne_of_lt lt)] at trail
      exact .inl ⟨slot,lt,ok,q,trail,mem⟩
    · exact .inr fail

#print axioms Replay.first

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
