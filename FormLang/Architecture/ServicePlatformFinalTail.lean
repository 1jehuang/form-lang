import FormLang.Architecture.ServicePlatformFinalGate
import FormLang.Architecture.ServicePlatformFinalReset
import FormLang.Architecture.ServicePlatformFinalFrame
import FormLang.Architecture.ServicePlatformFinalAccounts

/-! B's row consumes the continuation of the same LSR stream. Its reset
starts at that row's return. The receipt guard executes before formatting. Hardware interrupt
timing and the separate quota calls are outside this instruction trace. -/
namespace FormLang.Architecture.ServicePlatformFinalTail
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open BootSerialReturn (S Within)
open ServicePortLog (writes)
open ServicePlatformFinalGate (Gate handler)
open ServicePlatformExitReport (Report entry)
open ServicePlatformFinalReset (Retired)
open ServicePlatformExitReset (output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformExitBytes (Key)

variable {ram m : Bytes} {zr s y z : XSt} {B n : Nat} {lsr gf : Nat → Nat}
  {u : Sys.X86Trap.St} {p : ServiceRun.Pair staged B lsr} {a e : Event} {t : S}

structure Done (p : ServiceRun.Pair staged B lsr) (zr : XSt) (a : Event) (s : XSt) (e : Event)
    (t : S) (n : Nat) (y z : XSt) : Prop where
  report : Report (fun j => lsr (p.a.t.reads+j)) B e.ram (handler s e) t n true
  receipt : writes t.log = Receipt.line 0x202000 1 255
  cursor : ServicePlatformQueue.cursor (fun j => lsr (p.a.t.reads+j)) B 0 (writes t.log) = some t.reads
  reads : 52 ≤ t.reads ∧ t.reads ≤ 52*B
  matchesRow : writes t.log = writes p.d.t.log
  matchesReads : t.reads = p.d.t.reads
  retired : Retired zr a e.ram t y z
  routed : ServicePlatformRoute.Routed (fun j => lsr (p.a.t.reads+j)) e.ram (handler s e) t n true

theorem finish (d : Gate ram zr a u s m gf e)
    (p : ServiceRun.Pair staged B lsr) (w : Within B lsr) :
    ∃ t n y z, Done p zr a s e t n y z := by
  have shifted : Within B (fun j => lsr (p.a.t.reads+j)) := by
    intro j
    simpa only [Nat.add_assoc] using w (p.a.t.reads+j)
  obtain ⟨t,n,r⟩ := ServicePlatformExitReport.report_at true d.sample d.serial shifted
  have serial := r.run
  rw [d.serial] at serial
  obtain ⟨line,cursor,bytes,reads⟩ := ServicePlatformExitCursor.compareB p w d.sample serial r.pc
  have cost := ServicePlatformConsole.bounds cursor
  rw [line, Receipt.width, Nat.zero_add, Nat.zero_add] at cost
  obtain ⟨y,z,ret⟩ := ServicePlatformFinalReset.retire d.safe d.mem d.sample r
  exact ⟨t,n,y,z,r,line,cursor,cost,bytes,reads,ret,
    ServicePlatformRoute.route d.sample d.text d.serial d.setup r⟩

theorem Done.exact (o : Done p zr a s e t n y z) {reads : Nat} (offset : reads = p.a.t.reads) (j : Nat) :
    ServicePlatformExitTail.runAt true (fun i => lsr (reads+i)) s e j =
      if j = n then some (t,output z) else none := by
  rw [offset]
  have r := o.retired
  exact ServicePlatformExitTail.exact_at true (s := s) (a := e) o.report o.routed
    (ServicePlatformExitReplay.replay_at true o.report.ready r.path r.ret r.effect r.route
      r.branch r.ra r.next) j

/-- The second ABI scan consumes the first completed ledger. This is not
a statement that the word projection executed the quota hook. -/
theorem Done.close {x v s₁ t₁ n₁ y₁}
    (o : Done p zr a s e t n y z) (prev : ServicePlatformExitTail.Done p x v s₁ a t₁ n₁ y₁ zr)
    (r : Nat → Nat) : ServicePlatformFinalAccounts.Closed t₁ y₁ (entry t) y r :=
  ServicePlatformFinalAccounts.close prev.retired o.retired.path o.retired.effect o.retired.route r

variable (d : Gate ram zr a u s m gf e) (o : Done p zr a s e t n y z)
include d o

theorem input : ServicePlatformExitCuts.Input true e.ram (handler s e) (entry t) y :=
  ⟨d.mem,d.reset,d.sample.incoming,o.report.ready,o.report.call,o.retired.path,
    o.retired.ret,o.retired.effect⟩

theorem reset : ServicePlatformStep.Trace 0x100cb0 (entry t)
    0x100521 (ServicePlatformInitABI.back y) 11284 :=
  (ServicePlatformExitSteps.trace_at (input d o)).trans
    (ServicePlatformStep.Steps.one trivial (ServicePlatformExitReturn.step_at (input d o)))

theorem tables : ServicePlatformUserTables.Tables (byte (output z)) :=
  ServicePlatformFinalFrame.tables d.mem o.report.ready o.retired.effect o.retired.outside d.normal.tables

theorem kept (j : Nat) (key : Key j) :
    byte (output z) j = ServicePlatformIntDescriptor.overlay ram ram j := by
  refine (ServicePlatformFinalFrame.off d.mem o.report.ready o.retired.effect o.retired.outside j
    ?_ ?_ ?_).trans (d.kept j key) <;> unfold Key at key <;> omega

theorem exterior {dev : Bytes} (eq : ∀ j, ¬ ServicePlatform.reserved j → m j = dev j)
    (j : Nat) (outside : ¬ ServicePlatform.reserved j) : byte (output z) j = dev j := by
  have span := outside
  unfold ServicePlatform.reserved at span
  rw [ServicePlatformFinalFrame.off d.mem o.report.ready o.retired.effect o.retired.outside j
    (by omega) (by omega) (by omega), d.normal.frame]
  refine (ServicePlatformIntFrame.exit_off_at true m (u := ServicePlatformExitRun.user u s 0x200044)
    d.live.top j ?_).trans (eq j outside)
  change j < 0x116fc8 ∨ 0x117000 ≤ j
  omega

#print axioms finish
#print axioms Done.exact
#print axioms Done.close
#print axioms input
#print axioms reset
#print axioms tables
#print axioms kept
#print axioms exterior
end FormLang.Architecture.ServicePlatformFinalTail
