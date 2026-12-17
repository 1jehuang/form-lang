import FormLang.Architecture.ServiceResidentWeaveCompare
import FormLang.Architecture.ServiceResidentWeaveErase
import FormLang.Architecture.ServiceResidentWeaveOutcomes
import FormLang.Architecture.ServiceResidentWeavePattern
import FormLang.Architecture.ServiceResidentWeaveResolve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)
variable {ram : Bytes} {origin : XSt}

/-- Every published paid occurrence, including one whose final transport
is refused, supplies a live starting machine. The same visit witnesses
the recorded policy and every alternative mixed execution from it. -/
def Execution (ram : Bytes) (pulses : List ServiceResidentBus.Pulse)
    (answers : List Hardware.ServiceDma.Reply) (dev : Device)
    (nonce : Nat) (row : Circulate.Row) (req : Request) : Prop :=
  ∃ out result n u z next o final w,
    Resume.Jump ram dev row.sel row.entry row.report req out result n ∧
    ∃ job : Visit ram dev req row.report.target.cpu out n u z next o final w,
      Expiration.Policy (rep := row.report) pulses answers nonce row.entry job ∧
      Burst.Mixed (rep := row.report) pulses answers job ∧
      Paid (rep := row.report) pulses answers nonce row.entry job

def Contract (ram : Bytes) (origin : XSt) : Prop :=
  ∀ {ie st data irq pulses v answers header batch s j t f rows last legs dst i row req},
    Relay.execute origin ie st data irq pulses = some (.active v,answers) →
    Bootstrap.Run ram origin ie st data irq pulses v header batch s j t f rows last legs dst →
    (Fence.published rows legs)[i]? = some row →
    ServiceResidentCalls.work row.entry = some req →
    Execution ram pulses answers (f i) header.nonce row req

theorem protect (policies : Expiration.Contract ram origin) : Contract ram origin := by
  intro ie st data irq pulses v answers header batch s j t f rows last legs dst i row req actual run hit work
  obtain ⟨_,_,_,att⟩ := Interrupt.indexed run hit
  obtain ⟨_,_,_,_,_,_,_,_,_,jump,job,policy⟩ := (policies actual run hit).1 req work
  have txt := (att.before.picked att.scan.pick).armed.text
  exact ⟨_,_,_,_,_,_,_,_,_,jump,job,policy,Burst.mixed policy.trace,
    paid att.job jump txt policy.trace⟩

/-- Use Paid.resolve for a maximal prefix, Paid.complete at a pending RET,
and Paid.cleared for a third tick. Fixed 64-bit sequential projection;
no device interleaving inside an IRQ, C or hardware reachability claim. -/
theorem execute (ram : Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Bootstrap.Contract ram x ∧
      (∀ ie st d irq, Responsive.ResponsiveInput st irq → Responsive.Progress ram x ie st d irq) ∧
      Conform.Checked ram x ∧ Fulfill.Approved ram x ∧ Fence.Contract ram x ∧
      Interrupt.Contract ram x ∧ Expiration.Contract ram x ∧ Burst.Contract ram x ∧ Contract ram x := by
  obtain ⟨x,boot,init,progress,checked,approved,box,jobs,policies,mixed⟩ := Burst.execute ram cpu plan
  exact ⟨x,boot,init,progress,checked,approved,box,jobs,policies,mixed,protect policies⟩

#print axioms Contract
#print axioms protect
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
