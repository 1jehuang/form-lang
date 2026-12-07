import Std

/-! M4.1 fragment: aligned, non-overlapping abstract words, ordinary loads and
stores, one-entry flushes and MFENCE. No locked operations or fairness claim. -/
namespace FormLang.Experiments.X86Tso

structure State where
  mem : Nat → Nat
  buf : Nat → List (Nat × Nat) -- oldest first, indexed by CPU

def initial : State := ⟨fun _ => 0, fun _ => []⟩

def store (s : State) (cpu addr value : Nat) : State :=
  { s with buf := fun c => if c = cpu then s.buf c ++ [(addr,value)] else s.buf c }

def load (s : State) (cpu addr : Nat) : Nat :=
  ((s.buf cpu).reverse.find? (fun w => w.1 == addr)).map Prod.snd |>.getD (s.mem addr)

def flush (s : State) (cpu : Nat) : Option State := do
  let (a,v) :: rest := s.buf cpu | none
  return ⟨fun x => if x = a then v else s.mem x,
          fun c => if c = cpu then rest else s.buf c⟩

/-- A fence may retire only after all earlier local stores have flushed. -/
def fenceReady (s : State) (cpu : Nat) : Prop := s.buf cpu = []

/-- Store buffering witness: both private stores have issued but neither
cross-load sees the peer's store. Both local loads forward their own store. -/
theorem sb_witness : let s := store (store initial 0 0 1) 1 1 1
    load s 0 1 = 0 ∧ load s 1 0 = 0 ∧ load s 0 0 = 1 ∧ load s 1 1 = 1 := by decide

/-- Two pending writes to one address: first flush publishes the older one,
while the writer still observes the newer one and cannot retire MFENCE. -/
theorem fifo_forwarding : let s := store (store initial 0 0 1) 0 0 2
    ((flush s 0).map fun t => (load t 1 0, load t 0 0, t.buf 0)) = some (1, 2, [(0,2)]) := by decide

end FormLang.Experiments.X86Tso
