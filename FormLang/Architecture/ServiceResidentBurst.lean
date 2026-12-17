import FormLang.Architecture.ServiceResidentBurstPaid
import FormLang.Architecture.ServiceResidentBurstCompare

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Sys.KService (Request)
open Preemption (Device)
variable {ram : Bytes} {origin : XSt}

/-- The same occurrence, charged call and live CPUs as the expiration
contract. A checked burst is an alternative within a user span, not an
assumption that traffic was absent from the underlying boot trace. -/
def Execution (ram : Bytes) (pulses : List ServiceResidentBus.Pulse)
    (answers : List Hardware.ServiceDma.Reply) (dev : Device)
    (nonce : Nat) (row : Circulate.Row) (req : Request) : Prop :=
  ∃ out result n u z next o final w,
    Resume.Jump ram dev row.sel row.entry row.report req out result n ∧
    ∃ job : Visit ram dev req row.report.target.cpu out n u z next o final w,
      Expiration.Policy (rep := row.report) pulses answers nonce row.entry job ∧
      Mixed (rep := row.report) pulses answers job

def Contract (ram : Bytes) (origin : XSt) : Prop :=
  ∀ {ie st data irq pulses v answers header batch s j t f rows last legs dst i row req},
    Relay.execute origin ie st data irq pulses = some (.active v,answers) →
    Bootstrap.Run ram origin ie st data irq pulses v header batch s j t f rows last legs dst →
    (Fence.published rows legs)[i]? = some row →
    ServiceResidentCalls.work row.entry = some req →
    Execution ram pulses answers (f i) header.nonce row req

theorem protect (policies : Expiration.Contract ram origin) : Contract ram origin := by
  intro ie st data irq pulses v answers header batch s j t f rows last legs dst i row req actual path hit work
  obtain ⟨_,_,_,_,_,_,_,_,_,jump,job,policy⟩ := (policies actual path hit).1 req work
  exact ⟨_,_,_,_,_,_,_,_,_,jump,job,policy,mixed policy.trace⟩

/-- Fixed 64-bit sequential projection with checked DMA. No claim about
physical enforcement, handler entry or unmodeled concurrent agents. -/
theorem execute (ram : Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Bootstrap.Contract ram x ∧
      (∀ ie st d irq, Responsive.ResponsiveInput st irq → Responsive.Progress ram x ie st d irq) ∧
      Conform.Checked ram x ∧ Fulfill.Approved ram x ∧ Fence.Contract ram x ∧
      Interrupt.Contract ram x ∧ Expiration.Contract ram x ∧ Contract ram x := by
  obtain ⟨x,boot,front,progress,checked,approved,frame,jobs,policies⟩ := Expiration.execute ram cpu plan
  exact ⟨x,boot,front,progress,checked,approved,frame,jobs,policies,protect policies⟩

#print axioms Contract
#print axioms protect
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
