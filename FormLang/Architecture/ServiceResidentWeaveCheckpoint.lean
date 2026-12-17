import FormLang.Architecture.ServiceResidentWeaveSuccess
import FormLang.Architecture.ServiceResidentWeaveTimeout
import FormLang.Architecture.ServiceResidentWeaveFrontier
import FormLang.Architecture.ServiceResidentWeaveLocate
import FormLang.Architecture.ServiceResidentWeaveBudget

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
open ServiceResidentWipe.Scrub (Text)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {nonce : Nat} {item : Sys.KResident.Entry} {rep : Resume.Report} {stop : XSt}
  {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- A certificate about the state at the end of a *continuing* prefix.
The caller may request software return at RET or deliver another timer.
These are alternatives from this mark, never two effects of one step. -/
structure Checkpoint (pulses : List ServiceResidentBus.Pulse) (answers : List Hardware.ServiceDma.Reply)
    (nonce : Nat) (item : Sys.KResident.Entry) (job : Visit ram dev q rep.target.cpu out n u z next o v w)
    (ps : List Action) (h : Mark) (ds : List Hardware.ServiceDma.Reply) : Prop where
  path : Play ram dev.setup (Interrupt.start dev.setup rep.target.cpu q u) ps h ds
  live : Live job.call h
  index : h.index = ticks ps
  credit : h.credit + count ps = 3
  debit : ServiceResident.Debit nonce rep.after item h.cpu
  code : Text (bytes h.cpu)
  probes : Probes ram (history pulses ps) (answers ++ ds) (bytes h.cpu)
  size : ds.length = (requests ps).length ∧ ps.length = ticks ps + count ps + ds.length

theorem Paid.checkpoint (call : Paid (rep := rep) pulses answers nonce item job)
    (path : Play ram dev.setup (Interrupt.start dev.setup rep.target.cpu q u) ps h ds) :
    Checkpoint (rep := rep) pulses answers nonce item job ps h ds := by
  obtain ⟨debit,code,seen⟩ := call.kept path
  obtain ⟨idx,credit,size⟩ := path.cost
  change h.index = 0 + ticks ps at idx
  exact ⟨path,path.live (Live.of_visit job),idx.trans (Nat.zero_add _),credit,debit,code,seen,size⟩

#print axioms Paid.checkpoint

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
