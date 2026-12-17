import FormLang.Architecture.ServiceResidentRenewPoll
import FormLang.Architecture.ServiceResidentRenewLastIO
import FormLang.Architecture.ServiceResidentRenewSchedule

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KResident (done)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {m lo hi : Nat}

/-- Cut from the *one* approved device walk, at its original absolute
positions. Every preceding operation is reflected in the two streams. -/
structure Scheduled (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) (m : Nat) (s : S) (lo hi : Nat) : Prop where
  prior : Notify.Cycle r st d m (.send s)
  reader : Reader ram origin nonce e a bank s
  seen : Mask.Seen st d s lo hi
  stop : Mask.pair d s = 0
  send : Traffic.Walk st hi (Traffic.send (done e.number)) j true (Traffic.send (done e.number))
  sent : s.sent ++ done e.number = Traffic.stream true ops
  rx : s.rx+2 = (Traffic.stream false ops).length

/-- This duration starts at the final publication. A wake counts as one
projected idle excursion. No bound here on when a wake is physically offered. -/
def duration (st : Status) (m i lo hi j : Nat) :=
  m + (Mask.acceptedCost (lo-i) (hi-lo) + Done.bill st hi j true 12 + 20524)

theorem scheduled (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) (p : Literal x.m.mem)
    (atEnd : ops = a.ops nonce e ++ Traffic.advance e.number ++ farewell e.number)
    (input : ServiceResident.Raw.Follows d 0 ops) :
    ∃ m s lo hi, Scheduled r m s lo hi := by
  obtain ⟨y,k,s,_,due,_,old,_,out,rx,reads⟩ := r.scheduled
  obtain ⟨low,high,sent,len⟩ := scheduled_io atEnd input
  have rest := suffix due atEnd
  rw [← reads] at rest
  obtain ⟨lo,hi,seen,stop,walk⟩ := farewell_walk (s := s) (d := d) rest
    (by rw [rx]; exact low) (by rw [rx]; exact high)
  exact ⟨_,s,lo,hi,old,reader r p old,seen,stop,walk,by rw [sent,out],by rw [rx,len]⟩

#print axioms Scheduled
#print axioms duration
#print axioms scheduled

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
