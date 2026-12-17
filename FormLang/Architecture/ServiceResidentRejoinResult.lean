import FormLang.Architecture.ServiceResidentRejoinEnd
import FormLang.Architecture.ServiceResidentRejoinProceed
import FormLang.Architecture.ServiceResidentRejoinOnce
import FormLang.Architecture.ServiceResidentRejoinHold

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
open Circulate (Row Chain)

/-- The paid owner cannot be charged or selected a second time in this
batch, even when a later reply cannot be sent or acknowledged. -/
def Follows (ram : Bytes) (origin : XSt) (hdr : Sys.KResident.Header) (f : Controller.Inputs)
    (st d : ServicePilotWirePoll.Status) (pulses : List ServiceResidentBus.Pulse)
    (answers : List Hardware.ServiceDma.Reply) (row : Row) (tail : List Entry) (s : Echo.S) :=
  Circulate.Boundary ram origin hdr row.entry.number row.report.after tail (Echo.machine s) ∧
  Circulate.start false (Echo.machine s) = Advance.start s ∧
  Probes ram pulses answers (bytes (Echo.machine s)) ∧
  (∀ prior, row.last = .ack prior → Circulate.after s = Circulate.after prior) ∧
  ∃ rows dst, Chain ram origin hdr f st d row.entry.number row.report.after tail false
      (Echo.machine s) (Circulate.after s) rows dst ∧
    Finished ram origin hdr pulses answers row.entry.number row.report.after rows dst ∧
    rows.length ≤ 15 ∧ Circulate.invoice rows dst ≤ 416031300 * rows.length + 20835 ∧
    ∀ (k : Nat) (other : Row), rows[k]? = some other →
      other.entry.frame.owner ≠ row.entry.frame.owner ∧
      Admission.account Admission.bankLayout other.sel row.entry.frame.owner = row.report.after row.entry.frame.owner ∧
      Admission.account Admission.bankLayout other.report.pub row.entry.frame.owner = row.report.after row.entry.frame.owner

theorem Arrival.follows (b : Arrival (f := f) (i := i) (rep := row.report) pulses answers hdr.nonce row.sel row.entry ref job ps ds h y t pub)
    (attempt : Circulate.Attempt ram origin hdr f st d i bank tail row) (plan : Remaining row tail)
    {steps s} (ex : Refusal.Exchange origin pub st d row.io.reads row.io.rx row.io.sent steps (.ack s)) :
    Follows ram origin hdr f st d (Weave.history pulses ps) (answers ++ ds) row tail s := by
  obtain ⟨boundary,start,seen,channels⟩ := b.next attempt ex
  obtain ⟨rows,dst,chain⟩ := b.drain attempt plan ex
  obtain ⟨bound,limit,off⟩ := plan.bounds attempt.small
  exact ⟨boundary,start,seen,channels,rows,dst,chain,finish chain seen,
    Nat.le_trans chain.prefix.2 limit,chain.price.2, fun _ _ hit => retained chain bound off hit⟩

/-- The real publication feeds the real transport. A short send or a
refused receipt has no continuation other than the recorded failed OUT. -/
def Result (ram : Bytes) (origin : XSt) (hdr : Sys.KResident.Header) (f : Controller.Inputs)
    (st d : ServicePilotWirePoll.Status) (pulses : List ServiceResidentBus.Pulse)
    (answers : List Hardware.ServiceDma.Reply) (row : Row) (tail : List Entry) (y t pub : XSt) : Prop :=
  Resume.Quiet (4126 + Resume.writing row.entry) (Resume.returned row.io row.report.target.cpu y)
      (Resume.stop row.io (updated row.report t pub)) ∧
  ∃ steps last, Refusal.Exchange origin pub st d row.io.reads row.io.rx row.io.sent steps last ∧
    ((∃ s, last = .ack s) ↔ ∃ s, row.last = .ack s) ∧
    (∀ ie irq, Resume.wire origin ie st d irq steps (Resume.stop row.io (updated row.report t pub)) = some last ∧
      Refusal.Terminal last) ∧
    5586 ≤ 4126 + Resume.writing row.entry + steps ∧
    4126 + Resume.writing row.entry + steps ≤ 416025728 ∧
    ((∃ base, last = .post (.scrub base (Done.last base false)) ∧ Failure ram pulses answers base) ∨
      ∃ s, last = .ack s ∧ Follows ram origin hdr f st d pulses answers row tail s)

theorem Arrival.result (b : Arrival (f := f) (i := i) (rep := row.report) pulses answers hdr.nonce row.sel row.entry ref job ps ds h y t pub)
    (attempt : Circulate.Attempt ram origin hdr f st d i bank tail row) (plan : Remaining row tail) :
    Result ram origin hdr f st d (Weave.history pulses ps) (answers ++ ds) row tail y t pub := by
  obtain ⟨steps,last,ex,same,exec⟩ := b.exchange attempt
  obtain ⟨lo,hi,_⟩ := b.link.budget b.reset b.publish ex
  refine ⟨b.link.quiet b.reset b.publish _,steps,last,ex,same,exec,lo,hi,?_⟩
  rcases Resume.terminal ex with bad | ⟨s,rfl⟩
  · obtain ⟨_,_,rfl,_⟩ := bad
    obtain ⟨base,eq,clean⟩ := b.link.failure b.reset b.publish ex
    exact .inl ⟨base,congrArg Refusal.State.post eq,clean⟩
  · exact .inr ⟨_,rfl,b.follows attempt plan ex⟩

#print axioms Arrival.follows
#print axioms Arrival.result

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
