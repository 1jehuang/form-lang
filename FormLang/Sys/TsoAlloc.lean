import FormLang.Sys.Tso

/-!
# FRAME_ALLOC: issue, cached pick, revalidation and return under x86-TSO

Correspondence: ../rust-kernel 9b2fada2b82aa806a272109c2b7c2ea58fb08655.
There is **no per-CPU frame magazine or batch refill** at this revision.
`crates/modelcheck/tests/loom_frame_alloc.rs::{world,cycle}` uses one global
SpinLock, two frames and an enabled initially empty recycle bitmap. Fresh
frames come from `crates/hal/src/mm.rs::alloc_contiguous(1)` via bump carve.
`FrameAllocator::alloc_frame` prefers bitmap `frame_bitmap::take_free`
(lowest set bit in this one-word case), then stack (empty here), then bump.
`try_dealloc_frame_inner` returns an issued frame via `frame_bitmap::release`.
The per-CPU cache here is instead exactly `pick[c]` in the kernel's own
`crates/hal/src/mm_smp_proofs.rs::Sys::step`. As there we start with BOTH
frames recycled (BM=3), not Loom's initial bump phase. `pick` caches lowest,
`take` rereads and, if needed, refreshes from BM as in `Mode.revalidate`.
`SpinLockGuard::unlocked` between them is optional in that harness, NOT
part of production `alloc_frame`. With no window a fresh lowest pick gives
production selection. `give` models successful return, not pin/CoW deferral.

`Event` supplies branches and private registers absent from straight-line
TOp. Every shared action uses Tso.exec1 or Tso.TStep, including arbitrary
single FIFO flushes. Successful `spinlock.rs::lock` is locked cmpxchg,
Drop a plain buffered store. Failed CAS/polling with no relevant side effects
stutter (drains are explicit). Take/free combine the read and enqueue:
from lock acquisition and before the first BM store there is no competing
buffer to flush, and competitors can only fail acquisition. At most one BM
write pending per holder (even repeated updates after flush are allowed).
Failed allocation leaves the pool unchanged. Extra private actions and arbitrary
lock windows allowed. Any Nat CPU, any finite number of cycles, no fairness.
No unrelated stores in the projection, no DMA, TLB, charge or aliases,
no compiler/refinement proof. Aligned WB words as in Tso. Scrub forwarding
is checked separately, not a proof of payload lifetime or the Rust code.
-/
namespace FormLang.Sys.Tso.Alloc
open Isa

abbrev Mem := Nat → Nat
abbrev Buf := List (Nat × Nat)

def put {α : Type} (f : Nat → α) (i : Nat) (v : α) := fun j => if j = i then v else f j

@[simp] theorem overwrite {α : Type} (f : Nat → α) (i : Nat) (v w : α) :
    put (put f i v) i w = put f i w := by funext j; unfold put; split <;> simp_all

@[simp] theorem reset {α : Type} (i : Nat) (v : α) :
    put (fun _ => v) i v = fun _ => v := by funext j; simp [put]

structure S where
  m : Mem
  buf : Nat → Buf := fun _ => []
  inside : Nat → Bool := fun _ => false
  held : Nat → Nat := fun _ => 0
  pick : Nat → Nat := fun _ => 0

def start : S := { m := fun a => if a = 1 then 3 else 0 }

def free (v b : Nat) : Prop :=
  (b = 1 ∧ (v = 1 ∨ v = 3)) ∨ (b = 2 ∧ v ≥ 2)
instance (v b : Nat) : Decidable (free v b) := by unfold free; infer_instance

def lowest (v : Nat) := if v = 3 then 1 else v

def choose (check : Bool) (v p : Nat) := if check && !decide (free v p) then lowest v else p

theorem fresh_pick (v : Nat) : choose true v (lowest v) = lowest v := by
  simp [choose]

theorem revalidate {v : Nat} (hv : v ≤ 3) (p : Nat) :
    choose true v p = 0 ∧ v = 0 ∨ free v (choose true v p) := by
  simp [choose, lowest, free]; grind

/-- Arithmetic in the transition rules agrees with the kernel's two-bit
lowest, test, clear and set operations on every valid input. -/
theorem bitmap_ops : ∀ v : Fin 4, ∀ b : Fin 3, b.val ≠ 0 →
    lowest v.val = (v.val &&& (4 - v.val)) ∧
    (free v.val b.val ↔ v.val &&& b.val ≠ 0) ∧
    (free v.val b.val → v.val - b.val = v.val &&& (3 - b.val)) ∧
    (¬free v.val b.val → v.val + b.val = v.val ||| b.val) := by
  decide +kernel

-- Scratch registers 0 and 1 hold the corresponding constants, 2 the store value.
def regs (x : Nat) : Mem := fun k => if k = 1 then 1 else if k = 2 then x else 0

def load (s : S) (i : Nat) := readB (s.buf i) s.m 1

theorem load_exec (s : S) (i : Nat) :
    exec1 (.basic (.ld 3 1)) (regs 0) (s.buf i) s.m =
      some (upd (regs 0) 3 (load s i), s.buf i, s.m) := rfl

def store (s : S) (i a v : Nat) : S :=
  { s with buf := put s.buf i (s.buf i ++ [(a,v)]) }

theorem store_exec (s : S) (i a v : Nat) (ha : a ≤ 1) :
    exec1 (.basic (.st a 2)) (regs v) (s.buf i) s.m =
      some (regs v, (store s i a v).buf i, s.m) := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp [exec1, regs, store, put]

inductive Event (check : Bool) : S → S → Prop where
  | acq (s : S) (i : Nat) (m' : Mem)
      (cas : exec1 (.cmpxchg 3 0 0 1) (regs 0) (s.buf i) s.m =
        some (upd (regs 0) 3 0, [], m')) :
      Event check s { s with m := m', inside := put s.inside i true }
  | pick (s : S) (i : Nat) (lock : s.inside i = true) :
      Event check s { s with pick := put s.pick i (lowest (load s i)) }
  | take (s : S) (i : Nat) (lock : s.inside i = true) (clean : s.buf i = [])
      (empty : s.held i = 0) (b : Nat) (sel : b = choose check (load s i) (s.pick i))
      (ok : b ≠ 0) : Event check s
        { store s i 1 (if free (load s i) b then load s i - b else load s i) with held := put s.held i b }
  | give (s : S) (i : Nat) (lock : s.inside i = true) (clean : s.buf i = [])
      (own : s.held i ≠ 0) : Event check s
        { store s i 1 (load s i + s.held i) with held := put s.held i 0 }
  | drop (s : S) (i : Nat) (lock : s.inside i = true) :
      Event check s { store s i 0 0 with inside := put s.inside i false }
  | drain (s : S) (i : Nat) (b : Buf) (m : Mem)
      (flush : TStep ⟨[], regs 0, s.buf i⟩ s.m ⟨[], regs 0, b⟩ m) :
      Event check s { s with m := m, buf := put s.buf i b }

inductive Run (check : Bool) : S → Prop where
  | init : Run check start
  | step {s t} : Run check s → Event check s t → Run check t

/-- Exact accounting. Bits 1 and 2 represent frames 0 and 1. -/
structure Pool (h : Nat → Nat) (v : Nat) : Prop where
  bound : v ≤ 3
  valid : ∀ i, h i ≤ 2
  unique : ∀ i j, h i ≠ 0 → h i = h j → i = j
  exactBits : ∀ b, 1 ≤ b → b ≤ 2 → (free v b ↔ ∀ i, h i ≠ b)

theorem Pool.issue {h v i b} (p : Pool h v) (e : h i = 0) (f : free v b) :
    Pool (put h i b) (v - b) := by
  have hv := p.bound
  unfold free at f
  have n := (p.exactBits b (by omega) (by omega)).mp f
  constructor
  · omega
  · intro j; have := p.valid j; unfold put; split <;> omega
  · intro j k; unfold put; have := n j; have := n k
    have := p.unique j k; grind
  · intro a lo hi
    by_cases eq : a = b
    · subst a
      constructor
      · unfold free; omega
      · intro all; simpa [put] using all i
    · have old := p.exactBits a lo hi
      have same : free (v - b) a ↔ free v a := by unfold free; omega
      rw [same, old]
      constructor
      · intro all j; unfold put; split <;> grind
      · intro all j; specialize all j; unfold put at all; split at all <;> grind

theorem Pool.give {h v i} (p : Pool h v) (own : h i ≠ 0) :
    Pool (put h i 0) (v + h i) := by
  have hv := p.bound
  have hi := p.valid i
  have busy : ¬ free v (h i) := fun f => (p.exactBits _ (by omega) hi).mp f i rfl
  unfold free at busy
  constructor
  · omega
  · intro j; have := p.valid j; unfold put; split <;> omega
  · intro j k; unfold put; have := p.unique j k; grind
  · intro a lo ha
    by_cases eq : a = h i
    · subst a
      constructor
      · intro _ j; unfold put; split
        · omega
        · intro he; exact ‹j ≠ i› (p.unique j i (by omega) he)
      · intro _; unfold free; omega
    · have same : free (v + h i) a ↔ free v a := by unfold free; omega
      rw [same, p.exactBits a lo ha]
      constructor
      · intro all j; unfold put; split <;> grind
      · intro all j; specialize all j; unfold put at all; split at all <;> grind

abbrev nilB : Nat → Buf := fun _ => []
abbrev out : Nat → Bool := fun _ => false

/-- FIFO publication invariant. Only the owner or the last releaser can have
pending writes. Account against the pending BM value, not stale memory. -/
inductive Safe : S → Prop where
  | idle {m h p} : m 0 = 0 → Pool h (m 1) → Safe ⟨m, nilB, out, h, p⟩
  | locked {m h p i} : m 0 = 1 → Pool h (m 1) → Safe ⟨m, nilB, put out i true, h, p⟩
  | written {m h p i v} : m 0 = 1 → Pool h v →
      Safe ⟨m, put nilB i [(1,v)], put out i true, h, p⟩
  | both {m h p i v} : m 0 = 1 → Pool h v →
      Safe ⟨m, put nilB i [(1,v),(0,0)], out, h, p⟩
  | releasing {m h p i} : m 0 = 1 → Pool h (m 1) →
      Safe ⟨m, put nilB i [(0,0)], out, h, p⟩

private theorem cas_ok {b m m'} (cas : exec1 (.cmpxchg 3 0 0 1) (regs 0) b m =
    some (upd (regs 0) 3 0, [], m')) : m 0 = 0 ∧ m' = upd m 0 1 := by
  cases b <;> simp [exec1, regs] at cas
  have eq := congrFun cas.1 3
  simp [upd] at eq
  exact ⟨eq, by simpa [eq] using cas.2.symm⟩

private theorem flush_ok {b m b' m'} (fl : TStep ⟨[], regs 0, b⟩ m ⟨[], regs 0, b'⟩ m') :
    ∃ a v, b = (a,v) :: b' ∧ m' = upd m a v := by
  cases fl; exact ⟨_, _, rfl, rfl⟩

@[simp] theorem inside_iff {i j} : put out i true j = true ↔ j = i := by simp [put, out]
@[simp] theorem here {α : Type} (f : Nat → α) (i : Nat) (x : α) : put f i x i = x := by
  simp [put]

private theorem at_head {i j a v b w} (eq : put nilB j w i = (a,v) :: b) :
    i = j ∧ w = (a,v) :: b := by
  unfold put nilB at eq; split at eq <;> simp_all

theorem Safe.step {s t} (inv : Safe s) (ev : Event true s t) : Safe t := by
  cases ev with
  | acq i m' cas =>
    obtain ⟨z, rfl⟩ := cas_ok cas
    cases inv with
    | idle l pool => exact .locked rfl pool
    | _ => simp_all
  | pick i lock =>
    cases inv <;> constructor <;> assumption
  | take i lock clean empty b sel ok =>
    cases inv <;> simp [out, put] at lock
    all_goals subst i
    · rename_i m h p i l pool
      have f := revalidate pool.bound (p i)
      change b = choose true (m 1) (p i) at sel
      rw [← sel] at f
      have fb := f.resolve_left (fun h => ok h.1)
      change Safe ⟨m, put nilB i [(1, if free (m 1) b then m 1 - b else m 1)],
        put out i true, put h i b, p⟩
      rw [ite_eq_left fb]
      exact .written l (pool.issue empty fb)
    · simp at clean
  | give i lock clean own =>
    cases inv <;> simp [out, put] at lock
    all_goals subst i
    · rename_i m h p i l pool
      exact .written l (pool.give own)
    · simp at clean
  | drop i lock =>
    cases inv <;> simp [out, put] at lock
    all_goals subst i
    · rename_i m h p i l pool
      simp [store, nilB]; exact .releasing l pool
    · rename_i m h p i v l pool
      simp [store]; exact .both l pool
  | drain i b m fl =>
    obtain ⟨a,v,eq,rfl⟩ := flush_ok fl
    cases inv <;> simp only at eq
    · contradiction
    · contradiction
    all_goals
      obtain ⟨rfl, eq'⟩ := at_head eq
      simp at eq'
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq'
      simp
    · exact .locked (by assumption) ‹_›
    · exact .releasing (by assumption) ‹_›
    · exact .idle rfl ‹_›

theorem Run.safe {s} (r : Run true s) : Safe s := by
  induction r with
  | init =>
    apply Safe.idle rfl
    constructor
    · exact Nat.le_refl 3
    · intro; decide
    · simp
    · change ∀ b, 1 ≤ b → b ≤ 2 → (free 3 b ↔ ∀ _ : Nat, 0 ≠ b)
      simp [free]; omega
  | step _ ev ih => exact ih.step ev

theorem mutex {s} (r : Run true s) {i j} (a : s.inside i = true) (b : s.inside j = true) :
    i = j := by
  cases r.safe <;> simp [put, out] at a b <;> exact a.trans b.symm

theorem no_double_issue {s} (r : Run true s) {i j} (h : s.held i ≠ 0)
    (same : s.held i = s.held j) : i = j := by
  cases r.safe <;> rename_i pool <;> exact pool.unique i j h same

/-- Includes forwarding while the BM write has not reached memory. -/
theorem holder_view {s} (r : Run true s) {i} (l : s.inside i = true) :
    Pool s.held (load s i) := by
  cases r.safe <;> simp [out, put] at l <;> subst i
  · assumption
  · simp [load, readB]; assumption

theorem held_not_free {s} (r : Run true s) {i j} (l : s.inside i = true)
    (own : s.held j ≠ 0) : ¬ free (load s i) (s.held j) := by
  have p := holder_view r l
  exact fun f => (p.exactBits _ (by omega) (p.valid j)).mp f j rfl

theorem no_leak {s} (r : Run true s) (unlocked : s.m 0 = 0) (done : ∀ i, s.held i = 0) :
    s.m 1 = 3 := by
  cases r.safe with
  | @idle m h p _ pool =>
    change ∀ i, h i = 0 at done
    change m 1 = 3
    have a := (pool.exactBits 1 (by decide) (by decide)).mpr (by simp [done])
    have b := (pool.exactBits 2 (by decide) (by decide)).mpr (by simp [done])
    simp [free] at a b; omega
  | _ => simp_all

/-- A scrub immediately followed by exposure on its CPU forwards zero
regardless of earlier buffered writes or old contents. -/
theorem scrub_forward (b : Buf) (m : Mem) (addr : Nat) :
    readB (b ++ [(addr,0)]) m addr = 0 := by simp [readB, List.foldl_append]

/-- Concrete unlocked window: CPU 0 caches bit 1, drops the lock, CPU 1
issues bit 1, then CPU 0 reacquires. The safe and mutant runs share it. -/
private theorem window (check : Bool) : ∃ s, Run check s ∧ s.inside 0 = true ∧
    s.buf 0 = [] ∧ s.held 0 = 0 ∧ s.held 1 = 1 ∧ s.pick 0 = 1 ∧ load s 0 = 2 := by
  have a : Run check start := .init
  have b := a.step (.acq _ 0 _ rfl)
  have c := b.step (.pick _ 0 rfl)
  have d := c.step (.drop _ 0 rfl)
  have e := d.step (.drain _ 0 _ _ .flush)
  have f := e.step (.acq _ 1 _ rfl)
  have g := f.step (.pick _ 1 rfl)
  have h := g.step (.take _ 1 rfl rfl rfl 1 (by cases check <;> rfl) (by decide))
  have j := h.step (.drop _ 1 rfl)
  have k := j.step (.drain _ 1 _ _ .flush)
  have l := k.step (.drain _ 1 _ _ .flush)
  have n := l.step (.acq _ 0 _ rfl)
  exact ⟨_, n, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem refresh_observed : ∃ s, Run true s ∧ s.held 0 = 2 ∧ s.held 1 = 1 := by
  obtain ⟨s,r,l,c,e,h,p,v⟩ := window true
  have t := r.step (.take _ 0 l c e 2 (by rw [v,p]; rfl) (by decide))
  exact ⟨_,t,rfl,h⟩

theorem stale_pick_double_issue : ∃ s, Run false s ∧ s.held 0 = 1 ∧ s.held 1 = 1 := by
  obtain ⟨s,r,l,c,e,h,p,v⟩ := window false
  have t := r.step (.take _ 0 l c e 1 (by rw [v,p]; rfl) (by decide))
  exact ⟨_,t,rfl,h⟩

inductive Path (s : S) : S → Prop where
  | refl : Path s s
  | step {u t} : Path s u → Event true u t → Path s t

/-- The returned bit can actually be reissued to a different CPU. -/
theorem recycle_observed : ∃ s t, Run true s ∧ s.held 0 = 1 ∧
    Path s t ∧ t.held 0 = 0 ∧ t.held 1 = 1 := by
  have a : Run true start := .init
  have b := a.step (.acq _ 0 _ rfl)
  have c := b.step (.pick _ 0 rfl)
  have d := c.step (.take _ 0 rfl rfl rfl 1 rfl (by decide))
  have e := d.step (.drop _ 0 rfl)
  have f := e.step (.drain _ 0 _ _ .flush)
  have g := f.step (.drain _ 0 _ _ .flush)
  have path := (fun {s} (_ : Run true s) => Path.refl (s := s)) g
  have h := path.step (.acq _ 0 _ rfl)
  have j := h.step (.give _ 0 rfl rfl (by decide))
  have k := j.step (.drop _ 0 rfl)
  have l := k.step (.drain _ 0 _ _ .flush)
  have m := l.step (.drain _ 0 _ _ .flush)
  have n := m.step (.acq _ 1 _ rfl)
  have o := n.step (.pick _ 1 rfl)
  have p := o.step (.take _ 1 rfl rfl rfl 1 rfl (by decide))
  exact ⟨_,_,g,rfl,p,rfl,rfl⟩

/-- Replacing CAS with load then store lets both CPUs read unlocked and
enter, even in a finished Tso.Reach execution. -/
def racy : Cfg := init (List.replicate 2 [.basic (.ld 4 1), .basic (.st 1 3)])

theorem racy_acquire : ∃ d, Reach racy d ∧ Final d ∧ reg d 0 4 = 0 ∧ reg d 1 4 = 0 := by
  apply exists_final_of_check racy (fun d => reg d 0 4 = 0 ∧ reg d 1 4 = 0)
  decide +kernel

/-- Shared projection of a straight-line fragment. Registers are private
and may be chosen afresh for each fragment. For take/give the computed
store operand is supplied in advance, since TOp lacks the bit operations.
The choice is constrained by Event, not by this hardware witness. -/
def Realized (s t : S) := ∃ i, (∀ j, j ≠ i → t.buf j = s.buf j) ∧
  ∃ p r r', TStep ⟨p, r, s.buf i⟩ s.m ⟨[], r', t.buf i⟩ t.m ∨
    ∃ mid, TStep ⟨p, r, s.buf i⟩ s.m mid s.m ∧ TStep mid s.m ⟨[], r', t.buf i⟩ t.m

private theorem load_store (s t : S) (i v : Nat)
    (b : t.buf = put s.buf i (s.buf i ++ [(1,v)])) (m : t.m = s.m) : Realized s t := by
  refine ⟨i, fun j ne => by simp [b,put,ne], [.basic (.ld 3 1), .basic (.st 1 2)],
    regs v, upd (regs v) 3 (load s i), .inr ⟨⟨[.basic (.st 1 2)],
      upd (regs v) 3 (load s i), s.buf i⟩, .exec rfl, ?_⟩⟩
  rw [b, here, m]; exact .exec rfl

theorem Event.realized {check s t} (ev : Event check s t) : Realized s t := by
  cases ev with
  | acq i m cas =>
    exact ⟨i, fun _ _ => rfl, [.cmpxchg 3 0 0 1], regs 0, upd (regs 0) 3 0,
      .inl (.exec (by cases h : s.buf i <;> simp [h, exec1] at cas ⊢ <;> exact cas))⟩
  | pick i _ => exact ⟨i, fun _ _ => rfl, [.basic (.ld 3 1)], regs 0, _, .inl (.exec (load_exec s i))⟩
  | take i _ _ _ b _ _ => exact load_store _ _ i _ rfl rfl
  | give i _ _ _ => exact load_store _ _ i _ rfl rfl
  | drop i _ =>
    exact ⟨i, fun j ne => by simp [store,put,ne], [.basic (.st 0 2)], regs 0, regs 0,
      .inl (.exec (store_exec s i 0 0 (by decide)))⟩
  | drain i b m fl =>
    exact ⟨i, fun j ne => by simp [put,ne], [], regs 0, regs 0, .inl (by simpa using fl)⟩

/-! ## Loom's single contiguous two-page region

For `world(None)` before both frames have been carved, interpret BM as
an *abstract* union of recycled and never-issued frames. This is a locked
sequential data correspondence, not a TSO simulation of separate fields.
`n` is pages already carved, `w` the actual bitmap word. There are no
holes or stack entries. For a successful return assume an issued, busy bit.
-/
def sources (n w : Nat) := (n = 0 ∧ w = 0) ∨ (n = 1 ∧ w ≤ 1) ∨ (n = 2 ∧ w ≤ 3)
def available (n w : Nat) := w + (if n = 0 then 3 else if n = 1 then 2 else 0)

def allocFrame (n w : Nat) : Nat × Nat × Nat :=
  if w ≠ 0 then (lowest w, n, w - lowest w)
  else if n < 2 then (n+1, n+1, 0)
  else (0,n,w)

theorem bitmap_or_carve {n w : Nat} (src : sources n w) :
    let (bit,n',w') := allocFrame n w
    bit = lowest (available n w) ∧ sources n' w' ∧
    available n' w' = available n w - bit := by
  unfold sources at src
  simp [allocFrame, sources, lowest, available]
  grind

theorem return_to_bitmap {n w b : Nat} (src : sources n w) (lo : 1 ≤ b) (hi : b ≤ 2)
    (busy : ¬ free (available n w) b) :
    b ≤ n ∧ sources n (w+b) ∧ available n (w+b) = available n w + b := by
  unfold sources at src
  simp [free, available] at busy
  simp [sources, available]; grind

end FormLang.Sys.Tso.Alloc
