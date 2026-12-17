import FormLang.Architecture.ServiceResidentInterruptCharge
import FormLang.Architecture.ServiceResidentInterruptSample
import FormLang.Architecture.ServiceResidentInterruptTight
import FormLang.Architecture.ServiceResidentInterruptUnitFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickReplay (Segment Match)
open ServicePilotTickSync (Sync)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPrefix (One Two)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Template Path Reference)
open Fence (Outside Alike Probes)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotLiveDecode (Text bytes)
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotCallWarm (prime)
open ServicePilotLoadedText (decodeAt ingress)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {rep : Resume.Report} {result : XSt} {e : Sys.KResident.Entry} {root : XSt}
variable {pulses : List ServiceResidentBus.Pulse} {replies : List Hardware.ServiceDma.Reply}

/-- All three portions are sampled against one exterior, not against
three independently loaded boots. -/
theorem Charge.frame {job : Visit ram dev q rep.target.cpu out n u z next o v w}
    (cut : Charge (rep := rep) job k pc y) (jump : Resume.Jump ram dev x e rep q out result n)
    (frame : Fence.Protected root rep) : Outside root y := by
  cases cut with
  | stage lt path =>
    obtain ⟨_,actual,same⟩ := Fence.stage_at jump _ (Nat.le_of_lt lt)
    cases Option.some.inj (actual.symm.trans path)
    exact frame.charged.trans same
  | user unit => exact frame.target.trans unit.checked.1
  | reset lt path =>
    obtain ⟨_,actual,same⟩ := Fence.reset_at jump _ (Nat.le_of_lt lt)
    cases Option.some.inj (actual.symm.trans path)
    exact frame.result.trans same

/-- Includes both sides of a switch, not only the canonical cut after
all switches at an offset. Arbitrary bursts are observations at a cut;
charges do not count the burst, its latency, or supervisor entry/exit. -/
structure Observed (pulses : List ServiceResidentBus.Pulse) (replies : List Hardware.ServiceDma.Reply)
    (job : Visit ram dev q rep.target.cpu out n u z next o v w) : Prop where
  billed : rep.service = ServiceResident.price q
  range : 4163 ≤ rep.service ∧ rep.service ≤ 4164 + 50*q.code.length ∧ rep.service ≤ 16960
  existsAt : ∀ k, (∃ p y, Charge (rep := rep) job k p y) ↔ k < rep.service
  each : ∀ {k p y}, Charge (rep := rep) job k p y → Probes ram pulses replies (bytes y)
  trace : ∀ {a ts}, Track job.call (start dev.setup rep.target.cpu q u) ts a →
    Sound job.call a ∧ Probes ram pulses replies (bytes a.cpu)
  returned : Probes ram pulses replies (bytes out)

theorem observe (jump : Resume.Jump ram dev x e rep q out result n) (job : Visit ram dev q rep.target.cpu out n u z next o v w)
    (frame : Fence.Protected root rep) (seen : Probes ram pulses replies (bytes root)) :
    Observed (rep := rep) pulses replies job := by
  obtain ⟨bill,lo,linear,hi,_⟩ := exact_price jump job
  refine ⟨bill,⟨lo,linear,hi⟩,charged jump job,
    fun point => seen.also (point.frame jump frame).byte, ?_,
    seen.also (frame.result.trans (retired jump)).byte⟩
  intro a ts tr
  have safe := tr.safe (begin_at _)
  exact ⟨safe,seen.also (frame.target.trans ((enter job.entry).trans safe.2)).byte⟩

#print axioms Charge.frame
#print axioms observe

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
