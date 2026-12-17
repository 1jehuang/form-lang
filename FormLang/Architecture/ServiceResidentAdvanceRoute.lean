import FormLang.Architecture.ServiceResidentAdvanceRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
open Sys.KReady.X64 (addr)

/-- Before a possible final flag clear only the CALL frame, idle spill
and cursor may change. This is a restriction on word memory, not caches. -/
def Keeps (x y : XSt) := ∀ a, ¬ Scheduler.Private a → a ≠ addr CUR → y.m.mem a = x.m.mem a

theorem Keeps.trans {x y z} (a : Keeps x y) (b : Keeps y z) : Keeps x z :=
  fun p off ne => (b p off ne).trans (a p off ne)

theorem Closed.keeps {x y} (a : Closed x y) : Keeps x y := by
  intro p off ne
  exact a p (by unfold Scheduler.Private at off; unfold Saves; omega) ne

/-- At the caller the only memory operands besides code refer to its
fixed stack. On the leaf, every generated load/store is authorized on
its current translation context. On the hit edge reuse Gate.Safe. -/
def Checked : State → Prop
  | .caller s => s.cpu.r RSP = 0x11af90
  | .native pc x => ∀ i, fetchX Sys.KReady.X64.program pc = some i → Allowed i x
  | .gate s => Gate.Safe s

structure Route (n : Nat) (s t : State) : Prop where
  path : run n s = some t
  before : ∀ {k u}, k < n → run k s = some u → Keeps s.cpu u.cpu ∧ Checked u

structure Span (n : Nat) (s t : State) : Prop extends Route n s t where
  last : Keeps s.cpu t.cpu

variable {n k : Nat} {s t u : State}

theorem Route.one (a : Checked s) (r : step s = some t) : Route 1 s t := by
  refine ⟨by rw [run,r]; rfl, ?_⟩
  intro k u lt p
  obtain rfl : k = 0 := by omega
  cases p; exact ⟨fun _ _ _ => rfl,a⟩

theorem Span.one (a : Checked s) (r : step s = some t) (mem : Keeps s.cpu t.cpu) : Span 1 s t :=
  ⟨Route.one a r,mem⟩

theorem Span.zero (s : State) : Span 0 s s :=
  ⟨⟨rfl,fun h => (Nat.not_lt_zero _ h).elim⟩,fun _ _ _ => rfl⟩

theorem Span.thenRoute (a : Span n s t) (b : Route k t u) : Route (n+k) s u := by
  refine ⟨join a.path b.path,?_⟩
  intro i v lt p
  by_cases h : i < n
  · exact a.before h p
  · rw [← Nat.add_sub_of_le (Nat.le_of_not_lt h), run_add, a.path] at p
    obtain ⟨frame, ok⟩ := b.before (k := i-n) (by omega) p
    exact ⟨a.last.trans frame,ok⟩

theorem Span.join (a : Span n s t) (b : Span k t u) : Span (n+k) s u :=
  ⟨a.thenRoute b.toRoute,a.last.trans b.last⟩

#print axioms Closed.keeps
#print axioms Span.one
#print axioms Span.thenRoute
#print axioms Span.join

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
