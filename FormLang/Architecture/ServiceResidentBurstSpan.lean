import FormLang.Architecture.ServiceResidentBurstLine

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Sys.KService (Request)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open Preemption (Device)
open ServicePilotLoadedText (decodeAt)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}

/-- Only billed guest instructions move the index. A quiet suffix always
exists from a charged cut, even if later interrupts would change it. -/
theorem span (loc : Located cl a) (len : Nat) :
    (∃ h, Line a h ∧ h.index = a.index + len) ↔ a.index + len ≤ n := by
  constructor
  · rintro ⟨h, line, atK⟩
    have bound := loc.capped line.exec
    rw [atK,Nat.add_sub_cancel_left] at bound
    exact bound
  · intro bound
    obtain ⟨_, last, path, _⟩ := loc.remaining
    let e : Mark := ⟨a.restore,0x2001a1,last,n,a.credit⟩
    have line : Line a e := ⟨Nat.le_trans (Nat.le_add_right _ _) bound,
      Interrupt.drive_iff.mp path,rfl,rfl⟩
    obtain ⟨h, pre, eq, _⟩ := line.split (a.index+len) (Nat.le_add_right _ _) bound
    exact ⟨_, pre, eq⟩

theorem limited (loc : Located cl a) (last : a.index = n) :
    Interrupt.drive 1 a.pc a.cpu = none := by
  cases hit : Interrupt.drive 1 a.pc a.cpu with
  | none => rfl
  | some y =>
    obtain ⟨pc,x⟩ := y
    have := loc.capped hit
    omega

#print axioms span
#print axioms limited

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
