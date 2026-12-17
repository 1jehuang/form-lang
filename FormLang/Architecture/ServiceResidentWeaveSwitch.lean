import FormLang.Architecture.ServiceResidentWeaveGate
import FormLang.Architecture.ServiceResidentWeaveFresh
import FormLang.Architecture.ServiceResidentWeaveFootprint
import FormLang.Architecture.ServiceResidentWeaveReload
import FormLang.Architecture.ServiceResidentWeaveReentry
import FormLang.Architecture.ServiceResidentWeaveCpu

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
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}

/-- Rebase only the existential proof witness. The state installed in the
result is exactly the output of the switch on the current memory. -/
theorem Live.returned (l : Live cl a) (paid : left+1 = a.credit) (cont : 0 < left)
    (sw : Switch ram s tick a.restore a.pc a.cpu left y v) :
    Live cl ⟨v,a.pc,y,a.index,left⟩ := by
  have cap := l.cap
  refine ⟨?_, l.idle, cont, show left ≤ 3 by omega⟩
  obtain ⟨ok,cs,ss,off⟩ := restored sw l.safe.inactive
  have kept := outside sw l.safe.ready
  obtain ⟨h,m,pre,rfl⟩ := l.witness
  obtain ⟨ext,same⟩ := rebase (x := h.cpu) m kept
  have cold := fresh (x := h.cpu) m sw.fresh
  have atPC := reload pre.1 cold ok cs ss off
  refine ⟨_,m,⟨atPC, pre.2.trans ext⟩,?_⟩
  simp only [paint, same]

theorem Live.painted (l : Live cl a) (m : Bytes) : Live cl (paint m a) := by
  refine ⟨?_,l.idle,l.pos,l.cap⟩
  obtain ⟨h,_,pre,rfl⟩ := l.witness
  exact ⟨h,m,pre,by simp only [paint,Burst.twice]⟩

theorem Step.live (r : Step ram s a t h ds) (l : Live cl a) : Live cl h := by
  cases r with
  | cpu run => exact (l.cpu run).1
  | io _ => exact l.painted _
  | irq paid cont sw => exact l.returned paid cont sw

theorem Play.live (p : Play ram s a ps h ds) (l : Live cl a) : Live cl h := by
  induction p with
  | nil => exact l
  | cons r _ ih => exact ih (r.live l)

#print axioms Live.returned
#print axioms Live.painted
#print axioms Step.live
#print axioms Play.live

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
