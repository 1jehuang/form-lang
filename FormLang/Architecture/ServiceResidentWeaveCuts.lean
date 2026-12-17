import FormLang.Architecture.ServiceResidentWeaveActions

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
  {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}

theorem Play.append (l : Play ram s a ps h ds) (r : Play ram s h qs e es) :
    Play ram s a (ps ++ qs) e (ds ++ es) := by
  induction l with
  | nil => exact r
  | cons step _ ih =>
    rw [List.append_assoc]
    exact .cons step (ih r)

theorem Play.split (path : Play ram s a (ps ++ qs) e es) :
    ∃ h ds rs, Play ram s a ps h ds ∧ Play ram s h qs e rs ∧ es = ds ++ rs := by
  induction ps generalizing a es with
  | nil => exact ⟨a, [], es, .nil a, path, rfl⟩
  | cons t ps ih =>
    rw [List.cons_append] at path
    cases path with
    | cons step tail =>
      obtain ⟨h, ds, rs, l, r, rfl⟩ := ih tail
      exact ⟨h, _, rs, .cons step l, r, (List.append_assoc _ _ _).symm⟩

#print axioms Play.append
#print axioms Play.split

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
