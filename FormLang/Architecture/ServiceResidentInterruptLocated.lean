import FormLang.Architecture.ServiceResidentInterruptSwitch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (Text bytes)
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
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a : Mark}

/-- Live text in the fixed 64-bit resident projection, including resumed points. -/
theorem Located.text (a0 : Located cl a) : Text (ServicePilotLoadedRun.load resident ram) a.cpu := by
  apply (Common.text ram a.cpu).mpr
  cases a0 with
  | first _ _ seg => exact (cl.decoded.run.every_prefix seg).text
  | afterTick point =>
    exact point.matched.sync.text (cl.decoded.run.every_prefix point.matched.reference).text

theorem Located.access (a0 : Located cl a) :
    (∃ op len, ServicePilotLoadedText.decodeAt (bytes a.cpu) a.pc = some (op,len) ∧
      0x200030 ≤ a.pc ∧ 0 < len ∧ a.pc+len ≤ 0x2001a2) ∧
    ∀ {op len}, ServicePilotLoadedText.decodeAt (bytes a.cpu) a.pc = some (op,len) →
      ∀ {wr v width}, attempt a.cpu op = some (wr,v,width) → Private a.cpu wr v width := by
  cases a0 with
  | first _ _ seg => exact Interrupt.pending cl seg
  | afterTick point => exact ⟨point.matched.pending, cached point.matched⟩

#print axioms Located.text
#print axioms Located.access
end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
