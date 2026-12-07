import FormLang.Experiments.X86Tso

/-! Both cores store 1 to distinct initially zero words, then load the other's
word. A full fence between store and load requires local fence readiness. -/
namespace FormLang.Experiments.StoreBufferLitmus
open X86Tso

structure Core where
  issued : Bool := false
  readback : Option Nat := none

/-- Exactly one event on this core: issue, drain or read. -/
def moves (fenced : Bool) (cpu peer : Nat) (s : State) (c : Core) : List (State × Core) :=
  (if !c.issued then [(store s cpu cpu 1, {c with issued := true})] else []) ++
  ((flush s cpu).toList.map fun t => (t,c)) ++
  (if c.issued && c.readback.isNone && (!fenced || decide (s.buf cpu = [])) then
    [(s,{c with readback := some (load s cpu peer)})] else [])

def reachable (lf rf : Bool) : Nat → List (State × Core × Core)
  | 0 => [(initial, {}, {})]
  | n+1 => (reachable lf rf n).flatMap fun (s,a,b) =>
    ((moves lf 0 1 s a).map fun (t,c) => (t,c,b)) ++
    ((moves rf 1 0 s b).map fun (t,c) => (t,a,c))

/-- Six events exhaust the two three-event threads. Reads are retained. -/
def bothZero (lf rf : Bool) : Bool :=
  (reachable lf rf 6).any fun (_,a,b) => a.readback == some 0 && b.readback == some 0

theorem fence_matrix :
    (bothZero false false, bothZero true false, bothZero false true, bothZero true true) =
    (true, true, true, false) := by decide

end FormLang.Experiments.StoreBufferLitmus
