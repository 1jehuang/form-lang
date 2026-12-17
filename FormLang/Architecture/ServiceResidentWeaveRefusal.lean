import FormLang.Architecture.ServiceResidentWeaveBranch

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

open BootInterrupt ServicePilotPrefixTimer
open ServicePilotDeliveredAD (OffTables primeAD_off)
open BootPair (token)

theorem Live.retire (l : Live cl a) (one : a.credit = 1) (t : Tick) :
    ∃ stop, Expiration.AtGate ram s a t.irr stop := by
  have timer := l.irq
  rw [one] at timer
  have delivery := (l.handler t).1
  have handler := (l.handler t).2.1.mpr one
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

theorem stop_unique {stop stop' : XSt} (x : Expiration.AtGate ram s a tick.irr stop)
    (y : Expiration.AtGate ram s a tick.irr stop') : stop = stop' :=
  congrArg Prod.snd (Option.some.inj (x.2.2.issued.symm.trans y.2.2.issued))

#print axioms Live.retire
#print axioms stop_unique
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
