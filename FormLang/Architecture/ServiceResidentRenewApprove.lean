import FormLang.Architecture.ServiceResidentRenewScheduled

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

theorem Scheduled.close (p : Scheduled r m s lo hi) (en : Mask.Enough irq s.reads (lo-s.reads-1)) :
    ∃ q, Cycle r st d irq (duration st m s.reads lo hi j) (Notify.post (.scrub q (Done.last q true))) ∧
      q.reads = j ∧ q.rx = (Traffic.stream false ops).length ∧ q.sent = Traffic.stream true ops ∧
      q.ax = 1 ∧ q.pc = 0x1003da := by
  obtain ⟨low,high,cap,v,clk,sel,reads⟩ := p.reader.ready.start.accept p.seen en
  subst hi
  have choice : Done.Choice st d irq s lo v :=
    ⟨p.seen,en,Nat.sub_pos_iff_lt.mp low,Nat.sub_pos_iff_lt.mp high,cap,clk,sel⟩
  obtain ⟨q,out,mem⟩ := p.reader.ready.reply clk sel p.stop p.send
  have run := Cycle.later p.prior p.reader (Decision.stop choice p.send out mem)
  have ax : q.ax = 1 := out.result
  refine ⟨q,?_,out.cursor,out.rx.trans p.rx,out.sent.trans ?_,ax,out.pc⟩
  · have len : (Traffic.send (done e.number)).length = 12 := by
      simp [Traffic.send,done,Sys.KResident.putLE_length]
      decide +kernel
    simp only [Done.extra,Done.finalState,out.pc,ax,ite_true,decide_true,len] at run
    exact run
  · simpa [Traffic.send,Function.comp_def,Traffic.Op.byte] using p.sent

#print axioms Scheduled.close
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
