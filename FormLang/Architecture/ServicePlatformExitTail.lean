import FormLang.Architecture.ServicePlatformExitGate
import FormLang.Architecture.ServicePlatformExitCursor
import FormLang.Architecture.ServicePlatformExitFuel
import FormLang.Architecture.ServicePlatformExitReplay

/-! Execute the decoded UART row and the reset/dispatch word projection
from a supplied live interrupt. Sampling the route and projecting the
quota hooks are not instruction execution. No second service run is used. -/
namespace FormLang.Architecture.ServicePlatformExitTail
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open BootSerialReturn (S Within)
open ServicePortLog (writes)
open ServicePlatformExitGate (Delivered handler)
open ServicePlatformExitReport (Report source)
open ServicePlatformExitReset (Retired output)
open ServicePlatformExitFuel (attempt)
open ServicePlatformIntRun (Event)

private def checked (x : XSt) (lsr : Nat → Nat) (m : Bytes) (n : Nat) : Option S := do
  let .valid := Receipt.route (BootTraceSample.sample x BootSerialAccess.outer.ra) Receipt.branches
    | none
  attempt lsr m n (source x)

def row (lsr : Nat → Nat) (s : XSt) (a : Event) (n : Nat) :=
  checked (handler s a) lsr a.ram n

private theorem accepted {x lsr m n}
    (ok : Receipt.route (BootTraceSample.sample x BootSerialAccess.outer.ra) Receipt.branches = .valid) :
    checked x lsr m n = attempt lsr m n (source x) := by
  unfold checked
  rw [ok]

def run (lsr : Nat → Nat) (s : XSt) (a : Event) (n : Nat) : Option (S × XSt) := do
  let t ← row lsr s a n
  let u ← ServicePlatformExitReplay.run t
  return (t,u)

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
  exact ⟨t,n,y,z,r,line,cursor,cost,bytes,reads,ret⟩

/-- The matched cursor and the selected B machine both come from this
executable row. Extra fuel is rejected even after a successful return. -/
theorem Done.exact (d : Done p x v s a t n y z) (j : Nat) :
    run lsr s a j = if j = n then some (t,output z) else none := by
  have actual := ServicePlatformExitFuel.exact_run.mpr ⟨d.report.run,d.report.pc⟩
  have step : row lsr s a j = attempt lsr a.ram j (source (handler s a)) :=
    accepted d.report.route
  rw [run,step]
  split
  · next eq =>
    simp only [eq,actual,Option.bind_eq_bind,Option.bind_some,
      ServicePlatformExitReplay.replay d.retired d.report.ready,pure]
  · next ne =>
    cases h : attempt lsr a.ram j (source (handler s a)) with
    | none => rfl
    | some => exact False.elim (ne (ServicePlatformExitFuel.unique h actual).2)

#print axioms finish
#print axioms Done.exact
end FormLang.Architecture.ServicePlatformExitTail
