import FormLang.Architecture.ServiceResidentWeaveMeasure
import FormLang.Architecture.ServiceResidentWeaveSwitch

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
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}
variable {item : Sys.KResident.Entry} {rep : Resume.Report} {result : XSt}
  {ps : List Action} {ds : List Hardware.ServiceDma.Reply}

/-- Resident reference counts, not timings. IRQs and DMA add actions but no user steps. -/
theorem price (job : Visit ram dev q rep.target.cpu out n u z next o v w)
    (jump : Resume.Jump ram dev x item rep q out result n)
    (path : Play ram dev.setup (Interrupt.start dev.setup rep.target.cpu q u) ps h ds) :
    ServiceResidentStage.cost q.code.length + (h.index+1) + (n-h.index) + 4128 = rep.service ∧
    ServiceResidentStage.cost q.code.length + (h.index+1) + 20521 ≤ 33353 ∧
    ps.length ≤ n + 2 + ds.length := by
  have live := path.live (Live.of_visit job)
  have le : h.index ≤ n := live.bound
  have pos := live.pos
  obtain ⟨idx, credit, _, total⟩ := path.cost
  change h.index = 0 + ticks ps at idx
  change h.credit + count ps = 3 at credit
  have paid := jump.price
  have cap := (Interrupt.exact_price jump job).2.2.2.1
  omega

#print axioms price

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
