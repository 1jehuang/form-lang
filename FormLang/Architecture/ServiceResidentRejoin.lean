import FormLang.Architecture.ServiceResidentRejoinIndex
import FormLang.Architecture.ServiceResidentRejoinResult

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
variable {ram : Bytes} {origin : XSt}

/-- Characterize scripts that run the paid guest to RET and take its
ordinary software return. Existence includes reset, publication and an
actual finished wire exchange. It does not require that exchange to succeed. -/
def Execution (ram : Bytes) (origin : XSt) (hdr : Sys.KResident.Header) (f : Controller.Inputs)
    (st d : ServicePilotWirePoll.Status) (pulses : List ServiceResidentBus.Pulse)
    (answers : List Hardware.ServiceDma.Reply) (i : Nat) (row : Circulate.Row) (q : Request) : Prop :=
  ∃ bank tail, Circulate.Attempt ram origin hdr f st d i bank tail row ∧ Remaining row tail ∧
  ∃ out ref n u z dest o v w,
    Resume.Jump ram (f i) row.sel row.entry row.report q out ref n ∧
    ∃ job : Visit ram (f i) q row.report.target.cpu out n u z dest o v w,
      Weave.Paid (rep := row.report) pulses answers hdr.nonce row.entry job ∧
      ∀ ps, (∃ ds h y t pub,
        Arrival (f := f) (i := i) (rep := row.report) pulses answers hdr.nonce row.sel row.entry ref job ps ds h y t pub ∧
        Result ram origin hdr f st d (Weave.history pulses ps) (answers ++ ds) row tail y t pub) ↔
          Weave.ticks ps = n ∧ Weave.count ps < 3

def Contract (ram : Bytes) (origin : XSt) : Prop :=
  ∀ {ie st d irq pulses v answers hdr batch s j t f rows last legs dst i row req},
    Relay.execute origin ie st d irq pulses = some (.active v,answers) →
    Bootstrap.Run ram origin ie st d irq pulses v hdr batch s j t f rows last legs dst →
    (Fence.published rows legs)[i]? = some row →
    ServiceResidentCalls.work row.entry = some req →
    Execution ram origin hdr f st d pulses answers i row req

theorem protect (mixed : Weave.Contract ram origin) : Contract ram origin := by
  intro ie st d irq pulses v answers hdr batch s j t f rows last legs dst i row req actual run hit work
  obtain ⟨bank,tail,att,plan⟩ := indexed run hit
  obtain ⟨_,_,_,_,_,_,_,_,_,jump,job,_,_,paid⟩ := mixed actual run hit work
  refine ⟨bank,tail,att,plan,_,_,_,_,_,_,_,_,_,jump,job,paid,?_⟩
  intro ps
  rw [← arrive att.job jump paid ps]
  constructor
  · rintro ⟨_,_,_,_,_,b,_⟩
    exact ⟨_,_,_,_,_,b⟩
  · rintro ⟨_,_,_,_,_,b⟩
    exact ⟨_,_,_,_,_,b,b.result att plan⟩

/-- Fixed 64-bit sequential projection. At the third delivery use the
separate Weave timeout path, not the successful guest return. No physical
IRQ, C reachability, device-filter deployment or authentication claim. -/
theorem execute (ram : Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Bootstrap.Contract ram x ∧
      (∀ ie st d irq, Responsive.ResponsiveInput st irq → Responsive.Progress ram x ie st d irq) ∧
      Conform.Checked ram x ∧ Fulfill.Approved ram x ∧ Fence.Contract ram x ∧
      Interrupt.Contract ram x ∧ Expiration.Contract ram x ∧ Burst.Contract ram x ∧
      Weave.Contract ram x ∧ Contract ram x := by
  obtain ⟨x,boot,init,progress,checked,approved,box,jobs,policies,mixed,thread⟩ := Weave.execute ram cpu plan
  exact ⟨x,boot,init,progress,checked,approved,box,jobs,policies,mixed,thread,protect thread⟩

#print axioms protect
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
