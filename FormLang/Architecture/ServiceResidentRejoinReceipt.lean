import FormLang.Architecture.ServiceResidentRejoinArrival
import FormLang.Architecture.ServiceResidentRejoinDenial
import FormLang.Architecture.ServiceResidentRejoinHistory
import FormLang.Architecture.ServiceResidentRejoinMatch
import FormLang.Architecture.ServiceResidentRejoinObserved
import FormLang.Architecture.ServiceResidentRejoinReuse
import FormLang.Architecture.ServiceResidentRejoinTable
import FormLang.Architecture.ServiceResidentRejoinWireCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
variable {ram : Bytes} {origin : XSt} {hdr : Sys.KResident.Header} {f : Controller.Inputs}
  {st d : ServicePilotWirePoll.Status} {i n : Nat} {bank : Bank} {tail : List Entry}
  {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {row : Circulate.Row} {q : Request} {out ref z dest o w y t pub : XSt} {u v : St} {h : Mark}
  {job : Visit ram (f i) q row.report.target.cpu out n u z dest o v w}
  {ps : List Weave.Action} {ds : List Hardware.ServiceDma.Reply}

/-- Repeat the transport from this publication, not the recorded CPU. The
old decision is used only to compare acceptance on the same tapes. -/
theorem Arrival.exchange (b : Arrival (f := f) (i := i) (rep := row.report) pulses answers hdr.nonce row.sel row.entry ref job ps ds h y t pub)
    (attempt : Circulate.Attempt ram origin hdr f st d i bank tail row) :
    ∃ steps last, Refusal.Exchange origin pub st d row.io.reads row.io.rx row.io.sent steps last ∧
      ((∃ s, last = .ack s) ↔ ∃ s, row.last = .ack s) ∧
      (∀ ie irq, Resume.wire origin ie st d irq steps
        (Resume.stop row.io (updated row.report t pub)) = some last ∧ Refusal.Terminal last) := by
  have anchor := (attempt.before.picked attempt.scan.pick).armed.toAnchor
  have arm := b.link.armed b.reset b.publish anchor
  obtain ⟨steps,last,ex⟩ := b.link.exchange b.reset b.publish arm st d row.io
  exact ⟨_,_,ex,(b.link.match_iff b.reset b.publish ex anchor).trans attempt.match_iff.symm,
    fun ie irq => ex.execute ie irq⟩

/-- The new machine has its own RAM and registers. Only the channels
are identified with those of the corresponding original ACK. -/
theorem Arrival.next (b : Arrival (f := f) (i := i) (rep := row.report) pulses answers hdr.nonce row.sel row.entry ref job ps ds h y t pub)
    (attempt : Circulate.Attempt ram origin hdr f st d i bank tail row)
    {steps s} (ex : Refusal.Exchange origin pub st d row.io.reads row.io.rx row.io.sent steps (.ack s)) :
    Circulate.Boundary ram origin hdr row.entry.number row.report.after tail (Echo.machine s) ∧
    Circulate.start false (Echo.machine s) = Advance.start s ∧
    Probes ram (Weave.history pulses ps) (answers ++ ds) (bytes (Echo.machine s)) ∧
    ∀ s', row.last = .ack s' → Circulate.after s = Circulate.after s' := by
  have before := attempt.before.picked attempt.scan.pick
  obtain ⟨mask,pc,_⟩ := b.link.endpoint b.reset b.publish ex attempt.small
  have link : Circulate.start false (Echo.machine s) = Advance.start s := by
    change Advance.State.caller ⟨if s.mask = 0 then _ else _,_⟩ = _
    rw [mask,Advance.start,pc]
  have probes := (b.link.answer_frame b.reset b.publish b.publish.path.run).2
  refine ⟨b.link.reuse b.reset b.publish ex before attempt.pending, link,
    probes.also (Fence.Outside.byte (Fence.exchange ex)),?_⟩
  intro s' ok
  have prior := attempt.exchange
  rw [ok] at prior
  obtain ⟨_,p,rx⟩ := b.link.walk b.reset b.publish ex
  obtain ⟨_,q,rx'⟩ := attempt.walk ok
  have sent := (b.link.cursors b.reset b.publish ex).2.2.1
  have sent' := (attempt.job.observed prior).2.2.1
  unfold Circulate.after
  rw [(p.unique q).1,rx,rx',sent,sent']

#print axioms Arrival.exchange
#print axioms Arrival.next

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
