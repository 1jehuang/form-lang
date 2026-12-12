import FormLang.Sys.Tso

/-!
# Concurrent page writeback under x86-TSO: no lost writes (G8, kernel P2)

One shared page, `n` writer CPUs and one writeback CPU (the cleaner).
`Tso` memory holds the PTE dirty bit `D` at address 0 and the page word at
address 1. Each writer has a `Tso` FIFO store buffer and a cached writable
translation `tlb`.

* `write i v`: with a cached writable translation the store goes into the
  writer's buffer. Without one, the write faults and the fault path sets
  `D := 1` atomically and caches the translation. The store is retried later.
  This step does not require an empty buffer: whether a hardware A/D assist
  drains the store buffer is left open, so the proof covers both cases.
* `flush i`: the `Tso` flush step.
* cleaner, `cpc = 0`: `lock cmpxchg [D], 1 -> 0` (Tso.exec1 `.cmpxchg`, see
  `exec_take`). On success it write-protects the page and starts a shootdown
  (`cpc = 1`, acks cleared). On failure nothing is dirty.
* `ack i` while `cpc = 1`: CPU `i`'s shootdown handler drops the translation
  and acknowledges with a locked operation, so its buffer is empty
  (Tso locked RMW retires only on an empty buffer).
* cleaner, `cpc = 1`: once every CPU has acked, go to `cpc = 2`.
* cleaner, `cpc = 2`: copy the page word to `disk` (a plain load, no own
  stores pending) and return to `cpc = 0`.

This is `shm_dirty`'s take / protect+acked flush / copy order, with the
dirty set as `D`.

## Proved

* `inv_reach`, `no_lost_write`: on every run, whenever the cleaner is idle
  and the page is clean, no writer has a writable translation or a pending
  store and `disk` equals memory. So every write is on disk or keeps the
  page dirty.

## Mutants (each loses a write; `decide` on a concrete run)

* `shootdown_needed`: skip the acks.
* `drain_needed`: the ack drops the translation without draining the buffer.
* `clear_before_copy_needed`: copy, then clear `D` and shoot down.

Observed: in this model the `cmpxchg` could be a plain load and store,
because the shootdown comes after it. It matters once the PTE word carries
other concurrently updated bits (open).
-/

namespace FormLang.Experiments.TsoWriteback
open FormLang.Sys.Tso Isa

structure Wr where
  tlb : Bool := false
  buf : List (Nat × Nat) := []
  ack : Bool := false

structure S (n : Nat) where
  wr : Fin n → Wr
  mem : Nat → Nat
  disk : Nat
  cpc : Nat

def setw {n} (f : Fin n → Wr) (i : Fin n) (c : Wr) : Fin n → Wr :=
  fun j => if j = i then c else f j

inductive Act (n : Nat) where
  | write (i : Fin n) (v : Nat)
  | flush (i : Fin n)
  | ack (i : Fin n)
  | clean
deriving DecidableEq

def write {n} (s : S n) (i : Fin n) (v : Nat) : S n :=
  let c := s.wr i
  if c.tlb then { s with wr := setw s.wr i { c with buf := c.buf ++ [(1, v)] } }
  else { s with wr := setw s.wr i { c with tlb := true }, mem := upd s.mem 0 1 }

def flush {n} (s : S n) (i : Fin n) : S n :=
  match (s.wr i).buf with
  | (a, v) :: rest => { s with wr := setw s.wr i { s.wr i with buf := rest }, mem := upd s.mem a v }
  | [] => s

def ack {n} (s : S n) (i : Fin n) : S n :=
  if s.cpc = 1 ∧ (s.wr i).buf = [] then
    { s with wr := setw s.wr i { s.wr i with tlb := false, ack := true } }
  else s

def clean {n} (s : S n) : S n :=
  if s.cpc = 0 then
    if s.mem 0 = 1 then
      { s with mem := upd s.mem 0 0, cpc := 1, wr := fun j => { s.wr j with ack := false } }
    else s
  else if s.cpc = 1 then
    if ∀ j, (s.wr j).ack = true then { s with cpc := 2 } else s
  else if s.cpc = 2 then { s with disk := s.mem 1, cpc := 0 }
  else s

def step {n} : Act n → S n → S n
  | .write i v, s => write s i v
  | .flush i, s => flush s i
  | .ack i, s => ack s i
  | .clean, s => clean s

def init (n : Nat) : S n := ⟨fun _ => {}, fun _ => 0, 0, 0⟩

def run {n} (s : S n) (as : List (Act n)) : S n := as.foldl (fun s a => step a s) s

/-! ## Steps are `Tso` steps -/

/-- The take is `lock cmpxchg`: `r1` holds the PTE address 0, `r2 = 1` expected, `r3 = 0` new. -/
theorem exec_take (r m : Nat → Nat) (h1 : r 1 = 0) (h2 : r 2 = 1) (h3 : r 3 = 0) :
    exec1 (.cmpxchg 4 1 2 3) r [] m =
      some (upd r 4 (m 0), [], if m 0 = 1 then upd m 0 0 else m) := by
  simp [exec1, h1, h2, h3]

/-- The locked take cannot retire while the cleaner has buffered stores. -/
theorem take_needs_empty (r m : Nat → Nat) (w) (b) :
    exec1 (.cmpxchg 4 1 2 3) r (w :: b) m = none := rfl

/-- A writer store with a cached translation: `r1` holds the page address 1. -/
theorem exec_store (r m : Nat → Nat) (b) (h1 : r 1 = 1) :
    exec1 (.basic (.st 1 5)) r b m = some (r, b ++ [(1, r 5)], m) := by
  simp [exec1, h1]

/-! ## Invariant -/

structure Inv {n} (s : S n) : Prop where
  idle : s.cpc = 0 → s.mem 0 = 0 → (∀ i, (s.wr i).tlb = false ∧ (s.wr i).buf = []) ∧ s.disk = s.mem 1
  acked : s.cpc = 1 → ∀ i, (s.wr i).ack = true → s.mem 0 = 0 →
    (s.wr i).tlb = false ∧ (s.wr i).buf = []
  copy : s.cpc = 2 → s.mem 0 = 0 → ∀ i, (s.wr i).tlb = false ∧ (s.wr i).buf = []
  cpc_le : s.cpc ≤ 2
  /-- Writers buffer only page stores, never PTE stores. -/
  buf_addr : ∀ i, ∀ w ∈ (s.wr i).buf, w.1 = 1

theorem inv_init (n) : Inv (init n) := by
  constructor <;> simp [init]

theorem inv_step {n} {s : S n} (I : Inv s) : ∀ a, Inv (step a s) := by
  have h1 := I.idle; have h2 := I.acked; have h3 := I.copy; have h4 := I.cpc_le; have h5 := I.buf_addr
  intro a
  cases a with
  | write i v =>
    simp only [step, write]; split
    · constructor <;> simp only [setw] at * <;> grind
    · constructor <;> simp only [setw, upd] at * <;> grind
  | flush i =>
    simp only [step, flush]; split
    · rename_i a v rest hb
      have ha : a = 1 := h5 i (a, v) (by simp [hb])
      subst ha
      constructor <;> simp only [setw, upd] at * <;> grind
    · exact I
  | ack i =>
    simp only [step, ack]; split
    · constructor <;> simp only [setw] at * <;> grind
    · exact I
  | clean =>
    simp only [step, clean]
    split
    · split
      · constructor <;> simp only [upd] at * <;> grind
      · exact I
    split
    · split
      · constructor <;> simp at * <;> grind
      · exact I
    split
    · constructor <;> simp at * <;> grind
    · exact I

theorem inv_run {n} {s : S n} (I : Inv s) : ∀ as, Inv (run s as)
  | [] => I
  | a :: as => inv_run (inv_step I a) as

theorem inv_reach {n} (as : List (Act n)) : Inv (run (init n) as) := inv_run (inv_init n) as

/-- No lost write: an idle cleaner and a clean page mean every writer is
drained and unmapped-for-write and the disk holds the page. -/
theorem no_lost_write {n} (as : List (Act n)) (hc : (run (init n) as).cpc = 0)
    (hd : (run (init n) as).mem 0 = 0) :
    (∀ i, ((run (init n) as).wr i).tlb = false ∧ ((run (init n) as).wr i).buf = []) ∧
      (run (init n) as).disk = (run (init n) as).mem 1 :=
  (inv_reach as).idle hc hd

/-! ## Mutants -/

/-- Lost write: idle cleaner, clean page, disk differs from memory. -/
def Lost {n} (s : S n) : Prop := s.cpc = 0 ∧ s.mem 0 = 0 ∧ s.disk ≠ s.mem 1

instance {n} (s : S n) : Decidable (Lost s) := by unfold Lost; infer_instance

/-- Mutant 1: the cleaner moves from `cpc = 1` to the copy without acks. -/
def cleanNoAck {n} (s : S n) : S n := if s.cpc = 1 then { s with cpc := 2 } else clean s

def stepM1 {n} : Act n → S n → S n
  | .clean, s => cleanNoAck s
  | a, s => step a s

theorem shootdown_needed :
    Lost ([.write 0 0, .write 0 5, .flush 0, .clean, .clean, .clean, .write 0 7, .flush 0].foldl
      (fun s a => stepM1 a s) (init 1)) := by decide

/-- Mutant 2: the ack drops the translation but leaves the buffer. -/
def ackNoDrain {n} (s : S n) (i : Fin n) : S n :=
  if s.cpc = 1 then { s with wr := setw s.wr i { s.wr i with tlb := false, ack := true } } else s

def stepM2 {n} : Act n → S n → S n
  | .ack i, s => ackNoDrain s i
  | a, s => step a s

theorem drain_needed :
    Lost ([.write 0 0, .write 0 5, .clean, .ack 0, .clean, .clean, .flush 0].foldl
      (fun s a => stepM2 a s) (init 1)) := by decide

/-- Mutant 3: copy first (`cpc = 0` copies and goes to 3), then clear `D`
(`cpc = 3` to 1), then shoot down and finish without copying. -/
def cleanCopyFirst {n} (s : S n) : S n :=
  if s.cpc = 0 then { s with disk := s.mem 1, cpc := 3 }
  else if s.cpc = 3 then
    if s.mem 0 = 1 then
      { s with mem := upd s.mem 0 0, cpc := 1, wr := fun j => { s.wr j with ack := false } }
    else { s with cpc := 0 }
  else if s.cpc = 1 then
    if ∀ j, (s.wr j).ack = true then { s with cpc := 0 } else s
  else s

def stepM3 {n} : Act n → S n → S n
  | .clean, s => cleanCopyFirst s
  | a, s => step a s

theorem clear_before_copy_needed :
    Lost ([.write 0 0, .write 0 5, .flush 0, .clean, .write 0 7, .flush 0, .clean, .ack 0, .clean].foldl
      (fun s a => stepM3 a s) (init 1)) := by decide

end FormLang.Experiments.TsoWriteback
