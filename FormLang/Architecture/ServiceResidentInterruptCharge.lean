import FormLang.Architecture.ServiceResidentInterruptUnit
import FormLang.Architecture.ServiceResidentInterruptIndex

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
local notation "stageCost" => ServiceResidentStage.cost

/-- Disjoint charge intervals. Transfer and Reclaim use the controller
interpreters; the middle interval uses the Invoke trace and live shim.
This counts reference work, not handler steps or wall-clock time. -/
inductive Charge (job : Visit ram dev q rep.target.cpu out n u z next o v w) : Nat → Nat → XSt → Prop where
  | stage {k : Nat} {h : Gate.S} (lt : k < stageCost q.code.length)
      (path : Transfer.run k (Transfer.entry rep.charged) = some h) :
      Charge job k h.pc h.cpu
  | user {i p : Nat} {y : XSt} (atI : UnitAt job i p y) :
      Charge job (stageCost q.code.length + i) p y
  | reset {j : Nat} {h : Gate.S} (lt : j < 4126)
      (path : Reclaim.drive j ⟨0x11e713,ServiceResidentReset.prime out⟩ = some h) :
      Charge job (stageCost q.code.length + (n+3) + j) h.pc h.cpu

theorem charged (jump : Resume.Jump ram dev x e rep q out result n) (job : Visit ram dev q rep.target.cpu out n u z next o v w) (k : Nat) :
    (∃ pc y, Charge (rep := rep) job k pc y) ↔ k < rep.service := by
  rw [jump.price]
  constructor
  · rintro ⟨p,y,point⟩
    cases point with
    | stage lt _ => omega
    | user unit => have := unit.bounds; omega
    | reset lt _ => omega
  · intro lt
    by_cases early : k < stageCost q.code.length
    · obtain ⟨_,exec,_⟩ := Fence.stage_at jump k (Nat.le_of_lt early)
      exact ⟨_,_,.stage early exec⟩
    by_cases user : k < stageCost q.code.length + (n+3)
    · obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
      obtain ⟨_,_,step⟩ := job.atUnit i (by omega)
      rw [eq]; exact ⟨_,_,.user step⟩
    obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt user)
    have bound : j < 4126 := by omega
    obtain ⟨_,exec,_⟩ := Fence.reset_at jump j (Nat.le_of_lt bound)
    rw [eq]; exact ⟨_,_,.reset bound exec⟩

#print axioms charged

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
