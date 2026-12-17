import FormLang.Architecture.ServiceResidentRepeatHandoff
import FormLang.Architecture.ServiceResidentRefillErased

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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Visit} {ph : Phase} {ie : Bool}
open ServiceResidentWipe

private theorem decisionExit {ram origin f nonce i count bank v sel e last xs u w n t}
    (d : Decision ram origin f nonce i count bank v sel e last xs u w n t) (P : Phase → Prop)
    (issue : ∀ io q, P (.issue io q))
    (fail : ∀ y, Refusal.Recovery origin last u w v.reads v.rx v.sent y →
      P (.failed (.post (.scrub y (Done.last y false))))) : P t := by
  cases d with
  | ready => exact issue _ _
  | exhausted _ _ _ recov _ _ => exact fail _ recov

theorem Cycle.erased {base : S} {scrub : Scrub.S} (p : Cycle (h := h) r u w irq m ph)
    (out : ph = .prior (.prior (Notify.post (.scrub base scrub))) ∨
      ph = .prior (.read (.scrub base scrub)) ∨ ph = .failed (.post (.scrub base scrub))) :
    ∃ ok, scrub.out = some (0xf4,Scrub.codeFor ok) ∧
      Cleared (Scrub.ram (bytes (machine base)) scrub.stores) ∧
      scrub.zf = true ∧ scrub.df = false ∧ scrub.ie = false ∧
      (∀ q, q < 16 → scrub.r q = if q = 0 then Scrub.codeFor ok else if q = 4 then 0x11b020 else 0) ∧
      (ok = true → ph = .prior (.prior (Notify.post (.scrub base scrub))) ∧
        base.sent = a.out ++ e.bytes h.nonce ++ Notify.payload e.number ++ Sys.KResident.done e.number ∧
        base.rx = Echo.cursor a+19 ∧ 21973 ≤ m) := by
  cases p with
  | previous prev _ =>
    obtain ⟨ok,res,zero,zf,df,ie,regs,success⟩ := prev.erased (base := base) (scrub := scrub) (by
      rcases out with h | h | h
      · exact .inl (Phase.prior.inj h)
      · exact .inr (Phase.prior.inj h)
      · contradiction)
    exact ⟨ok,res,zero,zf,df,ie,regs,fun yes => ⟨congrArg Phase.prior (success yes).1,(success yes).2⟩⟩
  | @next m v o ho =>
    obtain ⟨_,_,_,_,_,_,_,leg⟩ := ho
    revert out
    generalize eq : o.finish = terminal
    have dec := leg.decision
    rw [eq] at dec
    clear eq
    apply decisionExit dec
    · intro io q; rintro (h | h | h) <;> contradiction
    · intro y recov
      rintro (h | h | h) <;> cases h
      obtain ⟨_,res,_,zero,zf,df,ie,regs⟩ := fail_closed recov false u w irq
      exact ⟨false,res,zero,zf,df,ie,regs,by simp⟩

#print axioms Cycle.erased
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
