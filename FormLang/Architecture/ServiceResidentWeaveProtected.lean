import FormLang.Architecture.ServiceResidentWeaveGate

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
open ServiceResidentWipe.Scrub BootInterrupt ServicePilotPrefixTimer
open ServicePilotDeliveredAD (primeAD_off)
variable {stop : XSt} {irr : Nat → Bool}

/-- Refusal preserves exterior and ledger memory and leaves cleanup mapped. -/
theorem refused (l : Live cl a) (gate : Expiration.AtGate ram s a irr stop) :
    Outside a.cpu stop ∧ (∀ p, 0x11b020 ≤ p → stop.m.mem p = a.cpu.m.mem p) ∧
    ∀ old, ServiceResidentPages.Ready resident (bytes (ServicePilotRestoreRaw.raw stop old)) := by
  obtain ⟨d,handler,expired⟩ := gate
  have ready := l.safe.ready
  obtain ⟨sup,ctx⟩ := ServicePilotExitBridge.primed_warm (Same.ready ready)
  obtain ⟨w,call⟩ := ServicePilotExitBridge.issued_probe (irq := entry a.cpu _ s.gf) resident_checks.handler
    (sup.saved ctx (BootGate.trap .timer _ s.gf)) d.saved handler
  have eq : w = stop := congrArg Prod.snd (Option.some.inj (call.issued.symm.trans expired.issued))
  subst w
  have high (p : Nat) (lo : 0x11b020 ≤ p) : stop.m.mem p = a.cpu.m.mem p := by
    rw [call.memory p (by omega) (by change p ≠ 0x109000 + 40; omega)]
    have fields := d.saved.fields (p - (frame false + 120))
    rw [d.incoming.sp, Nat.add_sub_of_le (by rw [ServicePilotDenied.frame_val]; omega)] at fields
    rw [fields, ServicePilotPrefixTimer.entry, ServicePilotDenied.install_mem _ _ p (by unfold current; omega)
      (by rw [ServicePilotDenied.frame_val]; omega)]
    exact primeAD_off ready false (by
      intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega)
  refine ⟨?_, high, fun old => Controller.table_ready (ServicePilotRestoreRaw.byteTables call.supervisor.live.tables old)⟩
  intro p outside
  unfold reserved at outside
  by_cases low : p < 0x101000
  · exact refusal ready d handler expired p (.inl low)
  exact high p (by omega)

#print axioms refused
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
