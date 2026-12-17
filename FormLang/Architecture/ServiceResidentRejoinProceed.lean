import FormLang.Architecture.ServiceResidentRejoinAgenda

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

private theorem proceedCursor {x y m c} (p : Scheduler.Pick x y m c) :
    c.output.mem Sys.Kernel.CUR = Sys.Kernel.rec c.owner := by
  obtain ⟨_, ret, guard, eq, _⟩ := p.call
  rw [← ret.cur, ← eq]
  have := guard.base
  have := guard.align
  unfold Scheduler.owner Sys.Kernel.rec Sys.Kernel.TT
  omega

theorem Arrival.drain (b : Arrival (f := f) (i := i) (rep := row.report) pulses answers hdr.nonce row.sel row.entry ref job ps ds h y t pub)
    (attempt : Circulate.Attempt ram origin hdr f st d i bank tail row) (plan : Remaining row tail)
    {steps s} (ex : Refusal.Exchange origin pub st d row.io.reads row.io.rx row.io.sent steps (.ack s)) :
    ∃ rows dst, Circulate.Chain ram origin hdr f st d row.entry.number row.report.after tail false
      (Echo.machine s) (Circulate.after s) rows dst := by
  unfold Remaining at plan
  obtain ⟨_, _, hist⟩ := plan.history
  obtain ⟨_, _, run, order⟩ := plan.drain
  have pick := attempt.scan.pick
  have table := pick.after
  rw [proceedCursor pick, attempt.owner, ← pick.mask] at table
  exact b.link.drain b.reset b.publish ex (attempt.before.picked pick) attempt.pending
    attempt.small table hist run.1 run.2 order

#print axioms Arrival.drain

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
