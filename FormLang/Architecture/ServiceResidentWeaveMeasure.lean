import FormLang.Architecture.ServiceResidentWeaveClock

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

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {a h : Mark}
  {t : Action} {ps : List Action} {ds : List Hardware.ServiceDma.Reply}

theorem Step.cost (p : Step ram s a t h ds) :
    h.index = a.index + ticks [t] ∧ h.credit + count [t] = a.credit ∧
    ds.length = (requests [t]).length := by
  cases p with
  | cpu _ | io _ => exact ⟨rfl, rfl, rfl⟩
  | irq paid _ _ => exact ⟨rfl, paid, rfl⟩

theorem Play.cost (p : Play ram s a ps h ds) :
    h.index = a.index + ticks ps ∧ h.credit + count ps = a.credit ∧
    ds.length = (requests ps).length ∧ ps.length = ticks ps + count ps + ds.length := by
  induction p with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | @cons a t h ds ps e es step _ ih =>
    obtain ⟨idx, credit, replies⟩ := step.cost
    have total := length ([t] ++ ps)
    rw [← List.singleton_append]
    simp only [ticks_append, count_append, requests_append, List.length_append] at total ⊢
    omega

#print axioms Step.cost
#print axioms Play.cost

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
