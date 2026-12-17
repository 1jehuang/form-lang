import FormLang.Architecture.ServiceResidentInterruptBoundary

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
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {job : Visit ram dev q c out n u z next o v w}

/-- Which machine consumes each guest unit? A timer delivery or page
fill is not a fourth transfer. Each instruction is identified by its
live byte PC, not the offset of a presumed successful controller return. -/
inductive UnitAt (job : Visit ram dev q c out n u z next o v w) : Nat → Nat → XSt → Prop where
  | call : UnitAt job 0 0x200000 (prime (guest resident c u))
  | invoke {a h : Mark} {ls rs : List (Nat × Tick)}
      (cut : Cut job a ls rs) (before : a.index < n)
      (line : Line a h) (exactly : h.index = a.index + 1)
      (step : drive 1 a.pc a.cpu = some (h.pc,h.cpu))
      (rest : Track job.call h rs (finish (dev.plan n) v w)) :
      UnitAt job (a.index+1) a.pc a.cpu
  | ret : UnitAt job (n+1) 0x2001a1 w
  | software : UnitAt job (n+2) 0x200005 (leave w)

theorem Visit.atUnit (job : Visit ram dev q c out n u z next o v w) (k : Nat) (lt : k < n + 3) :
    ∃ pc x, UnitAt job k pc x := by
  by_cases last : k = n + 2
  · subst k; exact ⟨_,_,.software⟩
  by_cases ret : k = n + 1
  · subst k; exact ⟨_,_,.ret⟩
  cases k with
  | zero => exact ⟨_,_,.call⟩
  | succ i =>
    obtain ⟨a,_,_,atI,cut⟩ := job.cut i (by omega)
    have lo : a.index < n := by omega
    obtain ⟨_,line,eq,step,rest,_,_⟩ := cut.step lo
    rw [← atI]
    exact ⟨_,_,.invoke cut lo line eq step rest⟩

theorem UnitAt.bounds (unit : UnitAt job k pc x) : k < n + 3 := by
  cases unit <;> omega

#print axioms Visit.atUnit
#print axioms UnitAt.bounds

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
