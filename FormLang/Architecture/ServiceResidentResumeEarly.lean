import FormLang.Architecture.ServiceResidentResumeTotal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Repeat.Visit}
variable {rep : Report} {ie : Bool} {billIO : Nat} {last : Refusal.State}
open ServiceResidentWipe

theorem Early.erased {ph} (p : Early (h := h) r u w irq m ph) :
    ∃ (base : S) (scrub : Scrub.S) (ok : Bool), scrub.out = some (0xf4,Scrub.codeFor ok) ∧
      Cleared (Scrub.ram (bytes (machine base)) scrub.stores) ∧
      scrub.zf = true ∧ scrub.df = false ∧ scrub.ie = false ∧
      (∀ q, q < 16 → scrub.r q = if q = 0 then Scrub.codeFor ok else if q = 4 then 0x11b020 else 0) ∧
      (ph = .prior (.prior (Notify.post (.scrub base scrub))) ∨
      ph = .prior (.read (.scrub base scrub)) ∨ ph = .failed (.post (.scrub base scrub))) := by
  have shape : ∃ base scrub, ph = .prior (.prior (Notify.post (.scrub base scrub))) ∨
      ph = .prior (.read (.scrub base scrub)) ∨ ph = .failed (.post (.scrub base scrub)) := by
    have closed := p.closed
    cases p.cycle with
    | previous prev stop =>
      cases prev with
      | prior => exact ⟨_,_,.inl rfl⟩
      | refill _ outcome =>
        cases outcome with
        | probe read => simp [Repeat.latch,read.scan.entry.2.1,Repeat.enter] at stop
        | abort => exact ⟨_,_,.inr (.inl rfl)⟩
    | @next m v o ho =>
      obtain ⟨_,_,_,_,_,_,_,leg⟩ := ho
      have dec := leg.decision
      generalize o.ticks = ticks at dec
      generalize o.finish = terminal at dec closed ⊢
      cases dec with
      | ready => cases hchoice : Issue.choice o.sel o.entry <;> simp [latch,hchoice,Issue.target] at closed
      | exhausted => exact ⟨_,_,.inr (.inr rfl)⟩
  obtain ⟨base,scrub,out⟩ := shape
  obtain ⟨ok,res,zero,zf,df,ie,regs,_⟩ := p.cycle.erased out
  exact ⟨base,scrub,ok,res,zero,zf,df,ie,regs,out⟩

#print axioms Early.erased
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
