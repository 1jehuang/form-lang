import FormLang.Architecture.ServiceResidentExpirationReadback
import FormLang.Architecture.ServiceResidentExpirationResumption
import FormLang.Architecture.ServiceResidentExpirationReview
import FormLang.Architecture.ServiceResidentExpirationTerms

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed start events elapsed)
variable {ram : Bytes} {origin : XSt}

/-- A policy for each job at its position in the live run. The first
conclusion does not depend on a review or on success of the exchange.
With a checked receipt, the very same row and balances are covered. -/
def Contract (ram : Bytes) (origin : XSt) : Prop :=
  ∀ {ie st data irq pulses v replies header batch s j t f rows last legs dst i row},
    Relay.execute origin ie st data irq pulses = some (.active v,replies) →
    Bootstrap.Run ram origin ie st data irq pulses v header batch s j t f rows last legs dst →
    (Fence.published rows legs)[i]? = some row →
    (∀ req, ServiceResidentCalls.work row.entry = some req →
      Execution ram pulses replies (f i) header.nonce row req) ∧
    ∀ {old visits state fresh bs tape},
      Conform.Receipt header old visits state fresh bs tape data (Bootstrap.log rows legs) dst →
      ∃ grant, Conform.Authorized ram origin header f st data old fresh bs (Bootstrap.log rows legs) i row.entry row grant ∧
        Terms ram pulses replies (f i) header.nonce i row grant

theorem protect (jobs : Interrupt.Contract ram origin) : Contract ram origin := by
  intro ie st data irq pulses v replies header batch s j t f rows last legs dst i row actual run hit
  have guard := fun req => atIndex (req := req) jobs actual run hit
  refine ⟨guard, ?_⟩
  intro old visits state fresh bs tape cert
  obtain ⟨grant,auth⟩ := reviewed run hit cert
  exact ⟨grant,auth,terms auth guard⟩

/-- Fixed 64-bit projection. Retirement is an alternative at a charged
cut, not a claim that the same response is then published or that a
physical controller must deliver an interrupt. -/
theorem execute (ram : Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Bootstrap.Contract ram x ∧
      (∀ ie st d irq, Responsive.ResponsiveInput st irq → Responsive.Progress ram x ie st d irq) ∧
      Conform.Checked ram x ∧ Fulfill.Approved ram x ∧ Fence.Contract ram x ∧
      Interrupt.Contract ram x ∧ Contract ram x := by
  obtain ⟨x,boot,front,progress,checked,approved,frame,jobs⟩ := Interrupt.execute ram cpu plan
  exact ⟨x,boot,front,progress,checked,approved,frame,jobs,protect jobs⟩

#print axioms Contract
#print axioms protect
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
