import FormLang.Architecture.ServiceResidentResumeChannels
import FormLang.Architecture.ServiceResidentResumeBranch
import FormLang.Architecture.ServiceResidentResumeAck
import FormLang.Architecture.ServiceResidentResumeKeep
import FormLang.Architecture.ServiceResidentRefusalEnd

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
open ServiceResidentWipe

/-- The failed branch is an executed error OUT, not just a wire error code. -/
def Erased (last : Refusal.State) :=
  ∃ (base : S) (scrub : Scrub.S), last = .post (.scrub base scrub) ∧
      scrub.out = some (0xf4,0x11) ∧
      Cleared (Scrub.ram (bytes (machine base)) scrub.stores) ∧
      scrub.zf = true ∧ scrub.df = false ∧ scrub.ie = false ∧
      ∀ q, q < 16 → scrub.r q = if q = 0 then 0x11 else if q = 4 then 0x11b020 else 0

theorem terminal {origin v st d i r out n last}
    (p : Refusal.Exchange origin v st d i r out n last) :
    Erased last ∨ ∃ q, last = .ack q := by
  have shape : (∃ b t, last = .post (.scrub b t)) ∨ ∃ q, last = .ack q := by
    cases p with
    | short | refused => exact .inl ⟨_,_,rfl⟩
    | accepted => exact .inr ⟨_,rfl⟩
  rcases shape with ⟨b,t,rfl⟩ | ok
  · obtain ⟨out,_,zero,flags⟩ := p.erased
    exact .inl ⟨b,t,rfl,out,zero,flags⟩
  · exact .inr ok

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Repeat.Visit}
variable {rep : Report} {ie : Bool} {billIO : Nat} {last : Refusal.State}

/-- For every next attempt, irrespective of the incoming tape, the return
is either clean failure or the live continuation with its original prefix. -/
theorem Delivery.outcome (dly : Delivery (h := h) r u w irq m v o rep billIO last) :
    Erased last ∨ ∃ q, last = .ack q ∧
      q.sent = a.out ++ e.bytes h.nonce ++ Notify.payload e.number ++ o.entry.bytes h.nonce ∧
      q.rx = v.rx + 17 ∧ q.mask = Advance.remaining o.sel o.entry ∧
      q.pc = (if q.mask = 0 then 0x11eb05 else 0x11e541) ∧
      Refusal.Armed origin (Echo.machine q) ∧
      Controller.Sanitized ram o.entry rep.pending (Echo.machine q) ∧
      Admission.Holds rep.after (Echo.machine q) ∧ counter (Echo.machine q) ≤ o.entry.number ∧
      (Echo.machine q).r 15 = h.enabled ∧ Transmit.Ports (Echo.machine q) := by
  rcases terminal dly.exchange with bad | ⟨q,eq⟩
  · exact .inl bad
  obtain ⟨sent,rx,_⟩ := dly.sent eq
  obtain ⟨mask,pc,_⟩ := dly.endpoint eq
  rw [dly.channels.1] at sent
  exact .inr ⟨q,eq,sent,rx,mask,by rw [mask]; exact pc,dly.post eq⟩

#print axioms terminal
#print axioms Delivery.outcome

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
