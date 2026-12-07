/-! Two single-writer cores, initially zero, each store 1 and load the other's
address. A pending store can drain independently. A full fence between store
and load requires that core's store to drain first. This finite projection is
specific to this litmus, not a general x86 semantics or hardware validation. -/
namespace FormLang.Experiments.StoreBufferLitmus

structure Core where
  issued : Bool := false
  visible : Bool := false
  readback : Option Bool := none
  deriving DecidableEq, Repr

/-- Exactly one transition: issue the store, drain it, or execute the load. -/
def moves (fenced : Bool) (c other : Core) : List Core :=
  (if !c.issued then [{c with issued := true}] else []) ++
  (if c.issued && !c.visible then [{c with visible := true}] else []) ++
  (if c.issued && c.readback.isNone && (!fenced || c.visible) then
    [{c with readback := some other.visible}] else [])

abbrev State := Core × Core

def reachable (leftFence rightFence : Bool) : Nat → List State
  | 0 => [({}, {})]
  | n+1 => (reachable leftFence rightFence n).flatMap fun (a,b) =>
    ((moves leftFence a b).map fun a' => (a',b)) ++
    ((moves rightFence b a).map fun b' => (a,b'))

/-- Six transitions exhaust both three-event threads. Reads are retained. -/
def bothZero (leftFence rightFence : Bool) : Bool :=
  (reachable leftFence rightFence 6).any fun (a,b) =>
    a.readback == some false && b.readback == some false

theorem fence_matrix :
    (bothZero false false, bothZero true false, bothZero false true, bothZero true true) =
    (true, true, true, false) := by decide

end FormLang.Experiments.StoreBufferLitmus
