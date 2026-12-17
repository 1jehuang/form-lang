import FormLang.Architecture.ServiceResidentRenewHandoff

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
/-- The CPU after an actual NEXT, at absolute device cursors. The status
and RX tapes may have differed from the approved walk at any position. -/
structure Reader (ram : BootByteWalk.Bytes) (origin : XSt) (nonce : Nat) (e : Entry)
    (a : Transmit.Slot) (bank : Sys.KService.Bank) (s : S) : Prop where
  ready : Ready origin e.number s
  live : Controller.Live ram nonce e.number bank [] (machine s)
  table : Scheduler.Table (machine s) (Sys.Kernel.rec e.frame.owner) 0
  clean : Controller.CleanStage (machine s)
  sent : s.sent = a.out ++ e.bytes nonce ++ Notify.payload e.number
  rx : s.rx = Echo.cursor a+17
  polls : a.first+64 ≤ s.reads ∧ s.reads ≤ a.first+64000000

open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}

theorem reader (p : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) (m : Literal x.m.mem)
    (h : Notify.Cycle p u w k (.send s)) : Reader ram origin nonce e a bank s := by
  cases h with
  | drain _ old next =>
    obtain ⟨out,rx,lo,hi⟩ := Notify.acknowledged p old
    cases old with
    | accepted _ link passage =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,receipt⟩ := link
      cases next with
      | sent sent =>
        obtain ⟨ready,live,ring,clean⟩ := handoff receipt m passage sent
        obtain ⟨record,_,top,_,full⟩ := sent.record
        have size := full.mp rfl
        refine ⟨ready,live,ring,clean,?_,sent.rx.trans rx,?_⟩
        · rw [sent.sent,out,record,size,← Notify.length e.number,List.take_length]
        · have min := (Transmit.sent sent.walk).2.2.1
          rw [size] at min
          rw [sent.reads]
          omega

#print axioms reader

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
