import FormLang.Architecture.ServiceResidentWeaveProgress
import FormLang.Architecture.ServiceResidentWeaveBranch
import FormLang.Architecture.ServiceResidentWeaveReturn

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

/-- In the fixed 64-bit resident projection, a failed script has an executable
prefix ending immediately before a blocked CPU or interrupt action. -/
theorem Live.frontier (l : Live cl a) {ps : List Action}
    (miss : ¬ ∃ h ds, Play ram s a ps h ds) :
    ∃ ls t rs h ds, ps = ls ++ (t :: rs) ∧ Play ram s a ls h ds ∧ Live cl h ∧
      (¬ ∃ e es, Step ram s h t e es) ∧
      ((t = .cpu ∧ h.index = n ∧ h.pc = 0x2001a1 ∧ Interrupt.drive 1 h.pc h.cpu = none) ∨
        ∃ tick, t = .irq tick ∧ h.credit = 1 ∧ Expires ram s h tick) := by
  induction ps generalizing a with
  | nil => exact False.elim (miss ⟨_, _, .nil a⟩)
  | cons t ps ih =>
    by_cases can : ∃ h ds, Step ram s a t h ds
    · obtain ⟨h, ds, step⟩ := can
      have fail : ¬ ∃ e es, Play ram s h ps e es := by
        rintro ⟨_, _, tail⟩
        exact miss ⟨_, _, .cons step tail⟩
      obtain ⟨ls, act, rs, e, es, rfl, play, live, blocked, cause⟩ := ih (step.live l) fail
      exact ⟨t :: ls, act, rs, e, ds ++ es, rfl, .cons step play, live, blocked, cause⟩
    refine ⟨[], t, ps, a, [], rfl, .nil a, l, can, ?_⟩
    cases t with
    | io r => exact False.elim (can ⟨_, _, .io a r⟩)
    | irq tick =>
      rw [l.continue_iff tick] at can
      have pos := l.pos
      have one : a.credit = 1 := by omega
      exact .inr ⟨tick, rfl, one, (l.expires one tick).1⟩
    | cpu =>
      have eq : a.index = n := by
        refine Nat.le_antisymm l.bound (Nat.le_of_not_gt ?_)
        intro more
        obtain ⟨_, _, run⟩ := l.next more
        exact can ⟨_, _, .cpu run⟩
      refine .inl ⟨rfl, eq, (l.ret eq).1, ?_⟩
      cases run : Interrupt.drive 1 a.pc a.cpu with
      | none => rfl
      | some p => exact False.elim (can ⟨_, _, .cpu run⟩)

#print axioms Live.frontier
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
