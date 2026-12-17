import FormLang.Architecture.ServiceResidentExpirationOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed start events elapsed)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {irr : Nat → Bool} {stop : XSt}
open BootInterrupt ServicePilotPrefixTimer
open ServicePilotDeliveredAD (OffTables primeAD_off)
open BootPair (token)

theorem retire (loc : Interrupt.Located cl a) (last : a.credit = 1) (raised : irr 0 = true) :
    ∃ stop, AtGate ram s a irr stop := by
  have timer := loc.timer
  rw [last] at timer
  have delivery := TimerGate.deliver_prefix timer s.gf irr raised
  have handler := (TimerGate.outcomes timer s.gf irr raised).2.2 rfl
  let irq := entry a.cpu (view (load pilot ram) a.restore a.cpu a.pc) s.gf
  have off : OffTables (token false + 40) ∧ OffTables 0x117000 := by
    constructor <;> intro tenant <;> cases tenant <;>
      simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token]
  have one : irq.m.mem (token false + 40) = 1 := by
    simp [irq, entry, install, current, ServicePilotDenied.frame_val, token]
    exact (primeAD_off timer.ready false off.1).trans timer.budget
  have wanted : irq.m.mem 0x117000 = 129 := by
    simp [irq, entry, install, current, ServicePilotDenied.frame_val]
    exact (primeAD_off timer.ready false off.2).trans timer.expected
  obtain ⟨o, stop⟩ := ServicePilotExitBridge.expired resident_checks.handler resident_checks.term
    delivery.saved rfl one wanted handler
  exact ⟨o, delivery, handler, stop⟩

#print axioms retire

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
