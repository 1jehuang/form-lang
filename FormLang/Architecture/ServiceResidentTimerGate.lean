import FormLang.Architecture.ServiceResidentSame
import FormLang.Architecture.ServicePilotPrefixTimer

/-! IRQ0 delivery at a live boundary using the resident ELF. As in the pilot
model this assumes a raised, unshadowed interrupt. EOI is intent only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.TimerGate
open Backend.X64
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open BootPair (token)
open BootInterrupt (save Saved)
open ServicePilotPrefixTimer (IRQReady Prefix view supervisor entry)
open ServicePilotRetirement (snapshot)
open ServicePilotDeliveredAD (OffTables primeAD_off)
open ServicePilotTimerDeliver (acknowledged)
open ServicePilotAcceptStep (ofPic take step)

/-- The projection reads only the stack top written by the planned setup. -/
theorem snapshot_eq (mem mem' : Bytes) (u : St) (y : XSt) (pc : Nat) :
    view mem u y pc = snapshot resident mem' u y pc := by
  unfold view snapshot
  rw [BootTSS.planned_readback, BootTSS.planned_readback]
  simp only [BootTSS.setStack, BootTSS.planned]

variable {mem : Bytes} {u : St} {y : XSt} {pc k credit : Nat}

private theorem trace_off : OffTables 0x117000 := by
  intro t; cases t <;> simp [ServicePilotDenied.TableByte, Sys.KBootPages.root]

private theorem budget_off : OffTables (token false + 40) := by
  intro t; cases t <;> simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token]

structure Delivered (y : XSt) (v : St) (gf : Nat → Nat) (irr : Nat → Bool) : Prop where
  ack : acknowledged irr v = some 32
  taken : take (ofPic irr v) = some 32
  gate : ServicePilotIDT.target resident 32 false = some 0x100223
  accepted : ServicePilotTimerDeliver.accept resident irr (supervisor y) v gf = some (entry y v gf)
  stepped : step resident (supervisor y) gf (ofPic irr v) = some (entry y v gf)
  incoming : BootInterrupt.Incoming (entry y v gf) false
  saved : Saved (entry y v gf) (save (entry y v gf)) false
  handle : ServicePilotHandler.handle resident (entry y v gf) =
    some (ServicePilotHandler.branch 32 (y.m.mem 0x117000) (y.m.mem (token false + 40)) true)

/-- `ofPic` supplies the no-shadow condition. No independent gate, TSS,
IF, cache-hit, or saved-frame hypothesis at the boundary. The branch reads
the unmodified prefix budget. -/
theorem deliver (p : IRQReady mem u y pc credit) (gf : Nat → Nat)
    (irr : Nat → Bool) (raised : irr 0 = true) : Delivered y (view mem u y pc) gf irr := by
  have ready := Same.ready p.ready
  let v := view mem u y pc
  have ack := ServicePilotTimerDeliver.ack_irq0 irr raised v p.inv.1 p.inv.2.1
  have norm := ServicePilotIDT.normalized resident_checks.idt .timer (supervisor y) v p.cs p.top gf
  have accepted := (ServicePilotTimerDeliver.accept_irq0 irr raised (supervisor y) v gf
    p.inv.1 p.inv.2.1).trans norm
  have ctx := (ServicePilotExitBridge.primed_warm ready).2
  have root := ServicePilotDeliveredAD.primeAD_root ready false p.root
  have peer := ServicePilotDeliveredAD.primeAD_peer ready false p.peer
  obtain ⟨_, _, _, _, irq, a, saved, handle⟩ := ServicePilotTimerDeliver.timer
    resident_checks.handler resident_checks.idt ctx root peer irr raised v p.cs p.inv.2.1 p.top gf
  have eq := Option.some.inj (a.symm.trans accepted)
  subst irq
  refine ⟨ack, (ServicePilotAcceptStep.take_eq_ack irr v).trans ack,
    ServicePilotIDT.selected resident_checks.idt .timer false, accepted,
    (ServicePilotAcceptStep.step_eq_accept resident irr (supervisor y) v gf).trans accepted,
    (BootInterrupt.installed ctx root peer (BootGate.trap .timer v gf)).1, saved, ?_⟩
  have expected : (supervisor y).m.mem 0x117000 = y.m.mem 0x117000 :=
    primeAD_off ready false trace_off
  have budget : (supervisor y).m.mem (token false + 40) = y.m.mem (token false + 40) :=
    primeAD_off ready false budget_off
  rw [expected, budget, p.valid] at handle
  exact handle

theorem deliver_prefix (p : Prefix mem u y pc k credit) (gf : Nat → Nat)
    (irr : Nat → Bool) (raised : irr 0 = true) : Delivered y (view mem u y pc) gf irr :=
  deliver p.irq gf irr raised

/-- IRQ0 takes precedence over the expected software vector. Only the
last credit selects retirement. No claim about execution of either branch. -/
theorem outcomes (p : Prefix mem u y pc k credit) (gf : Nat → Nat)
    (irr : Nat → Bool) (raised : irr 0 = true) :
    let result := ServicePilotHandler.handle resident (entry y (view mem u y pc) gf)
    (credit = 3 → result = some ⟨.dispatch, true, 2⟩) ∧
    (credit = 2 → result = some ⟨.dispatch, true, 1⟩) ∧
    (credit = 1 → result = some ⟨.retire, true, 0⟩) := by
  dsimp only
  rw [(deliver_prefix p gf irr raised).handle, p.expected, p.budget]
  exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

#print axioms snapshot_eq
#print axioms deliver
#print axioms deliver_prefix
#print axioms outcomes
end FormLang.Architecture.ServiceResidentWitnessElf.TimerGate
