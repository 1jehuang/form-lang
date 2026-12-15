import FormLang.Architecture.ServicePlatformExitGate
import FormLang.Architecture.ServicePlatformExitCursor
import FormLang.Architecture.ServicePlatformExitFuel
import FormLang.Architecture.ServicePlatformExitReplay
import FormLang.Architecture.ServicePlatformRoute

/-! Execute the decoded UART row and the reset/dispatch word projection
from a supplied live interrupt. Decode from CLD through the receipt
guard and use the state it returns. The quota hooks remain projections. No second service run is used. -/
namespace FormLang.Architecture.ServicePlatformExitTail
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open BootSerialReturn (S Within)
open ServicePortLog (writes)
open ServicePlatformExitGate (Delivered handler)
open ServicePlatformExitReport (Report)
open ServicePlatformExitReset (Retired output)
open ServicePlatformExitFuel (attempt)
open ServicePlatformIntRun (Event)

def rowAt (i : Bool) (lsr : Nat → Nat) (s : XSt) (a : Event) (n : Nat) : Option S := do
  let src ← ServicePlatformRouteStep.handler a.ram (ServicePlatformExitWarm.irqAt i (a.kernel s))
  attempt lsr a.ram n src

def row (lsr : Nat → Nat) (s : XSt) (a : Event) (n : Nat) := rowAt false lsr s a n

def runAt (i : Bool) (lsr : Nat → Nat) (s : XSt) (a : Event) (n : Nat) : Option (S × XSt) := do
  let t ← rowAt i lsr s a n
  let u ← ServicePlatformExitReplay.linked i a.ram t
  return (t,u)

def run (lsr : Nat → Nat) (s : XSt) (a : Event) (n : Nat) := runAt false lsr s a n

variable {ram m : Bytes} {x v s y z : XSt} {B n : Nat} {lsr gf : Nat → Nat}
  {u : Sys.X86Trap.St} {p : ServiceRun.Pair staged B lsr} {a : Event} {t : S}

structure Done (p : ServiceRun.Pair staged B lsr) (x v s : XSt) (a : Event)
    (t : S) (n : Nat) (y z : XSt) : Prop where
  report : Report lsr B a.ram (handler s a) t n
  receipt : writes t.log = Receipt.line 0x201000 1 42
  cursor : ServicePlatformQueue.cursor lsr B 0 (writes t.log) = some t.reads
  reads : 52 ≤ t.reads ∧ t.reads ≤ 52*B
  matchesRow : writes t.log = writes p.a.t.log
  matchesReads : t.reads = p.a.t.reads
  retired : Retired x v a.ram t y z
  routed : ServicePlatformRoute.Routed lsr a.ram (handler s a) t n false

theorem finish (d : Delivered ram x v u s m gf a)
    (p : ServiceRun.Pair staged B lsr) (w : Within B lsr) :
    ∃ t n y z, Done p x v s a t n y z := by
  obtain ⟨t,n,r⟩ := ServicePlatformExitReport.report d.sample d.serial w
  have serial := r.run
  rw [d.serial] at serial
  obtain ⟨line,cursor,bytes,reads⟩ := ServicePlatformExitCursor.compare p w d.sample serial r.pc
  have cost := ServicePlatformConsole.bounds cursor
  rw [line, Receipt.width, Nat.zero_add, Nat.zero_add] at cost
  obtain ⟨y,z,ret⟩ := ServicePlatformExitReset.retire d.fits d.safe d.slot d.mem d.sample r
  exact ⟨t,n,y,z,r,line,cursor,cost,bytes,reads,ret,
    ServicePlatformRoute.route d.sample d.text d.serial d.setup r⟩

theorem exact_at (i : Bool)
    (r : Report lsr B a.ram (ServicePlatformExitWarm.irqAt i (a.kernel s)) t n i)
    (g : ServicePlatformRoute.Routed lsr a.ram (ServicePlatformExitWarm.irqAt i (a.kernel s)) t n i)
    (replay : ServicePlatformExitReplay.runAt i t = some y) (j : Nat) :
    runAt i lsr s a j = if j = n then some (t,y) else none := by
  have linked := (ServicePlatformExitReplay.linked_eq i g.reset).trans replay
  have actual := ServicePlatformExitFuel.exact_run.mpr ⟨g.run,r.pc⟩
  have step : rowAt i lsr s a j = attempt lsr a.ram j
      (ServicePlatformRoute.row i (ServicePlatformExitWarm.irqAt i (a.kernel s))) := by
    rw [rowAt,g.entered]; rfl
  rw [runAt,step]
  split
  · next eq =>
    simp only [eq,actual,Option.bind_eq_bind,Option.bind_some,
      linked,pure]
  · next ne =>
    cases h : attempt lsr a.ram j (ServicePlatformRoute.row i (ServicePlatformExitWarm.irqAt i (a.kernel s))) with
    | none => rfl
    | some => exact False.elim (ne (ServicePlatformExitFuel.unique h actual).2)

/-- The matched cursor and the selected B machine both come from this
executable row. Extra fuel is rejected even after a successful return. -/
theorem Done.exact (d : Done p x v s a t n y z) (j : Nat) :
    run lsr s a j = if j = n then some (t,output z) else none := by
  exact exact_at false (s := s) (a := a) d.report d.routed
    (ServicePlatformExitReplay.replay d.retired d.report.ready) j

#print axioms exact_at
#print axioms finish
#print axioms Done.exact
end FormLang.Architecture.ServicePlatformExitTail
