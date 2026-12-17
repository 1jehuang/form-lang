import FormLang.Architecture.ServiceResidentWeaveActions
import FormLang.Architecture.ServiceResidentWeaveDeterminism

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

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {a h e : Mark}
  {t : Action} {ps : List Action} {ds es : List Hardware.ServiceDma.Reply}

theorem Step.unique (p : Step ram s a t h ds) (r : Step ram s a t e es) :
    h = e ∧ ds = es := by
  cases p with
  | cpu run =>
    cases r with
    | cpu run' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans run'))
      exact ⟨rfl, rfl⟩
  | io => cases r; exact ⟨rfl, rfl⟩
  | irq paid _ sw =>
    cases r with
    | irq paid' _ sw' =>
      cases Nat.succ.inj (paid.trans paid'.symm)
      obtain ⟨rfl, rfl⟩ := identical sw sw'
      exact ⟨rfl, rfl⟩

theorem Play.unique (p : Play ram s a ps h ds) (r : Play ram s a ps e es) :
    h = e ∧ ds = es := by
  induction p generalizing e es with
  | nil => cases r; exact ⟨rfl, rfl⟩
  | cons step _ ih =>
    cases r with
    | cons step' tail' =>
      obtain ⟨rfl, rfl⟩ := step.unique step'
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

#print axioms Step.unique
#print axioms Play.unique
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
