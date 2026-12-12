import FormLang.Sys.TsoAlloc

/-!
# FRAME_ALLOC, arbitrary many 64-bit words

Projection of rust-kernel 5f8feb9a, crates/hal/src/{mm,frame_bitmap,frame_bump}.rs.
One initially fresh, contiguous, aligned n-page region, minimal covering bitmap,
empty stack, no address overflow. Address 0 is the lock, 1 is the bump cursor
(in pages, remaining length derived), 2+w is bitmap word w. Other metadata is
hidden. `take` flattens the word loop and trailing_zeros into a bit scan. Any
start word (even a stale hint) is safe. Completeness requires skipping no
free bits, as expected of bitmap_hint/summary/count. Not proving those caches.
Each owner may hold many frames. Return requires caller authority (no stale
handles), no outstanding DMA/CoW references. No payload, mapping, compiler or
Rust refinement claim. See scripts/check-tso-pool.py for source differential.
-/
namespace FormLang.Sys.Tso.Pool
open Isa Alloc

abbrev Held := Nat → Nat → Prop

def slot (f : Nat) := 2 + f / 64
def bit (m : Mem) (f : Nat) := (m (slot f)).testBit (f % 64)
def words (n : Nat) := (n+63) / 64
def take (n fromWord : Nat) (m : Mem) :=
  (List.range (words n * 64)).find? fun f => decide (fromWord ≤ f / 64) && bit m f

def clear (m : Mem) (f : Nat) := m (slot f) &&& ((2^64-1) ^^^ 2^(f%64))
def mark (m : Mem) (f : Nat) := m (slot f) ||| 2^(f%64)
def release (n : Nat) (m : Mem) (f : Nat) := decide (f / 64 < words n) && !bit m f

def alloc (n fromWord : Nat) (m : Mem) : Option (Nat × Nat × Nat) :=
  match take n fromWord m with
  | some f => some (f, slot f, clear m f)
  | none => if m 1 < n then some (m 1, 1, m 1 + 1) else none

/-- Direct alloc_contiguous, bypassing the bitmap even when free bits exist. -/
def carve (n count : Nat) (m : Mem) : Option Nat :=
  if 0 < count ∧ m 1 + count ≤ n then some (m 1 + count) else none

def grantRange (h : Held) (i lo hi : Nat) : Held :=
  fun j g => h j g ∨ (j = i ∧ lo ≤ g ∧ g < hi)

def grant (h : Held) (i f : Nat) : Held := fun j g => h j g ∨ (j = i ∧ g = f)
def revoke (h : Held) (f : Nat) : Held := fun j g => h j g ∧ g ≠ f

structure Account (n : Nat) (m : Mem) (h : Held) : Prop where
  bound : m 1 ≤ n
  valid : ∀ i f, h i f → f < m 1
  unique : ∀ i j f, h i f → h j f → i = j
  exactBits : ∀ f, bit m f ↔ f < m 1 ∧ ∀ i, ¬ h i f

variable {m : Mem} {h : Held} {n i f a v : Nat}

def frameAddr (base g : Nat) := base + (g / 64 * 64 + g % 64) * 4096

theorem addr_injective (base g : Nat) (eq : frameAddr base g = frameAddr base f) :
    g = f := by unfold frameAddr at eq; omega

/-- First nonzero word, then its least set bit, including nonzero `fromWord`. -/
theorem first_hit {fromWord : Nat} (sel : take n fromWord m = some f) :
    fromWord ≤ f / 64 ∧ bit m f ∧ f / 64 < words n ∧
    ∀ g, fromWord ≤ g / 64 → g < f → ¬bit m g := by
  unfold take at sel
  have lim := List.mem_range.mp (List.mem_of_find?_eq_some sel)
  obtain ⟨hit,as,bs,e,miss⟩ := List.find?_eq_some_iff_append.mp sel
  simp at hit
  refine ⟨hit.1,hit.2,by omega,?_⟩
  intro g lo lt b
  have mem : g ∈ List.range (words n * 64) := List.mem_range.mpr (by omega)
  have sorted := List.pairwise_lt_range (n := words n * 64)
  rw [e] at mem sorted
  rcases List.mem_append.mp mem with pre | post
  · simpa [lo,b] using miss g pre
  · have tail := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    rcases List.mem_cons.mp post with eq | rest
    · omega
    · have := tail g rest; omega

theorem clear_bit (m : Mem) (f g : Nat) :
    bit (upd m (slot f) (clear m f)) g ↔ bit m g ∧ g ≠ f := by
  by_cases e : slot g = slot f
  · have eq : g % 64 = f % 64 ↔ g = f := by unfold slot at e; omega
    have mask : Nat.testBit (2^64-1) (g%64) = true := by
      rw [Nat.testBit_two_pow_sub_one]; simp [Nat.mod_lt g (by decide : 0 < 64)]
    simp only [bit, upd, e, ite_true, clear, Nat.testBit_and, Nat.testBit_xor, mask]
    simp [Nat.testBit_two_pow,
      show f % 64 = g % 64 ↔ g = f from Eq.comm.trans eq]
  · have ne : g ≠ f := fun he => e (he ▸ rfl)
    simp [bit, upd, e, ne]

theorem mark_bit (m : Mem) (f g : Nat) :
    bit (upd m (slot f) (mark m f)) g ↔ bit m g ∨ g = f := by
  by_cases e : slot g = slot f
  · have eq : f % 64 = g % 64 ↔ g = f := by unfold slot at e; omega
    simp [bit, upd, e, mark, Nat.testBit_two_pow, eq]
  · have ne : g ≠ f := fun he => e (he ▸ rfl)
    simp [bit, upd, e, ne]

@[simp] theorem slot_ne (f : Nat) : 1 ≠ slot f := by unfold slot; omega
@[simp] theorem lock_ne (f : Nat) : slot f ≠ 0 := by unfold slot; omega

theorem Account.issue (p : Account n m h) (i fromWord : Nat)
    (ok : alloc n fromWord m = some (f,a,v)) :
    a ≠ 0 ∧ (∀ j, ¬h j f) ∧ Account n (upd m a v) (grant h i f) := by
  unfold alloc at ok
  split at ok
  · rename_i b sel
    obtain ⟨lt, fresh⟩ := (p.exactBits b).mp (first_hit sel).2.1
    simp at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    refine ⟨lock_ne _, fresh, ?_⟩
    constructor
    · simpa [upd] using p.bound
    · intro j g hj; simp [upd]; exact hj.elim (p.valid j g) (fun e => e.2.symm ▸ lt)
    · intro j k g hj hk; unfold grant at hj hk; have := p.unique j k g; grind
    · intro g; rw [clear_bit, p.exactBits]; simp [upd, grant]; grind
  · split at ok <;> simp at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    have fresh : ∀ j, ¬h j (m 1) := fun j hj => Nat.lt_irrefl _ (p.valid j _ hj)
    refine ⟨by decide, fresh, ?_⟩
    constructor
    · simp [upd]; omega
    · intro j g hj; simp [upd]; have := p.valid j g; unfold grant at hj; grind
    · intro j k g hj hk; unfold grant at hj hk; have := p.unique j k g; grind
    · intro g
      have same : bit (upd m 1 (m 1 + 1)) g = bit m g := by simp [bit, upd, Ne.symm (slot_ne g)]
      rw [same, p.exactBits]; simp [upd, grant]; grind

theorem Account.carved (p : Account n m h) (i count : Nat) (ok : carve n count m = some v) :
    v = m 1 + count ∧ (∀ j g, m 1 ≤ g → ¬h j g) ∧
    Account n (upd m 1 v) (grantRange h i (m 1) v) := by
  unfold carve at ok
  split at ok <;> simp at ok
  subst v
  have fresh : ∀ j g, m 1 ≤ g → ¬h j g := fun j g ge hj => Nat.not_lt.mpr ge (p.valid j g hj)
  refine ⟨rfl,fresh,?_⟩
  constructor
  · simp [upd]; omega
  · intro j g hj; simp [upd]; have := p.valid j g; unfold grantRange at hj; grind
  · intro j k g hj hk
    have := p.unique j k g; have := p.valid j g; have := p.valid k g
    unfold grantRange at hj hk; grind
  · intro g
    have same : bit (upd m 1 (m 1 + count)) g = bit m g := by simp [bit, upd, Ne.symm (slot_ne g)]
    rw [same, p.exactBits]; simp [upd, grantRange]; grind

theorem Account.give (p : Account n m h) (own : h i f) :
    f < m 1 ∧ release n m f ∧ Account n (upd m (slot f) (mark m f)) (revoke h f) := by
  have lt := p.valid i f own
  have busy : ¬bit m f := fun b => ((p.exactBits f).mp b).2 i own
  refine ⟨lt, ?_, ?_⟩
  · have := p.bound; simp [release, busy, words]; exact decide_eq_true (by omega)
  constructor
  · simpa [upd] using p.bound
  · intro j g hj; simp [upd]; exact p.valid j g hj.1
  · exact fun j k g hj hk => p.unique j k g hj.1 hk.1
  · intro g; rw [mark_bit, p.exactBits]; simp [upd, revoke]; grind

theorem exhausted (p : Account n m h) {fromWord : Nat}
    (hint : ∀ g, bit m g → fromWord ≤ g / 64) (fail : alloc n fromWord m = none) :
    ∀ g, g < n → ∃ j, h j g := by
  unfold alloc at fail
  split at fail <;> simp [take, List.find?_eq_none] at *
  rename_i miss
  intro g lt
  apply Classical.byContradiction; intro no
  have b := (p.exactBits g).mpr ⟨by omega, fun j hj => no ⟨j,hj⟩⟩
  have lim : g < words n * 64 := by unfold words; omega
  simpa [b] using miss g lim (hint g b)

/-! ## FIFO publication

Any Nat CPUs, any finite interleaving. Each operation reads the holder's
forwarded view, then enqueues one ordinary store. Scans contract private
calculation and loads: the holder's view is invariant under drains and no
competitor can write before unlock. Failed operations/polls stutter. As in
TsoAlloc, a successful cmpxchg is locked, release is a plain buffered zero.
The projection even permits multiple operations before a drain or unlock.
-/
structure State where
  mem : Mem
  buf : Nat → Buf
  inside : Nat → Bool
  held : Held

def view (s : State) (c : Nat) := readB (s.buf c) s.mem

def write (s : State) (c addr val : Nat) :=
  { s with buf := put s.buf c (s.buf c ++ [(addr,val)]) }

theorem load_exec (s : State) (c addr : Nat) :
    exec1 (.basic (.ld 3 0)) (fun _ => addr) (s.buf c) s.mem =
      some (upd (fun _ => addr) 3 (view s c addr), s.buf c, s.mem) := rfl

theorem store_exec (s : State) (c addr val : Nat) :
    let r := put (fun _ => addr) 1 val
    exec1 (.basic (.st 0 1)) r (s.buf c) s.mem =
      some (r, (write s c addr val).buf c, s.mem) := by simp [write, exec1, put]

inductive Event (n : Nat) : State → State → Prop where
  | acq (s : State) (c : Nat) (m' : Mem)
      (cas : exec1 (.cmpxchg 3 0 0 1) (regs 0) (s.buf c) s.mem =
        some (upd (regs 0) 3 0, [], m')) :
      Event n s { s with mem := m', inside := put s.inside c true }
  | issue (s : State) (c fromWord f a v : Nat) (lock : s.inside c = true)
      (ok : alloc n fromWord (view s c) = some (f,a,v)) :
      Event n s { write s c a v with held := grant s.held c f }
  | contiguous (s : State) (c count endPage : Nat) (lock : s.inside c = true)
      (ok : carve n count (view s c) = some endPage) :
      Event n s { write s c 1 endPage with
        held := grantRange s.held c (view s c 1) endPage }
  | give (s : State) (c f : Nat) (lock : s.inside c = true) (own : s.held c f)
      (ok : f < view s c 1 ∧ release n (view s c) f) :
      Event n s { write s c (slot f) (mark (view s c) f) with held := revoke s.held f }
  | drop (s : State) (c : Nat) (lock : s.inside c = true) :
      Event n s { write s c 0 0 with inside := put s.inside c false }
  | drain (s : State) (c : Nat) (b : Buf) (m : Mem)
      (flush : TStep ⟨[], regs 0, s.buf c⟩ s.mem ⟨[], regs 0, b⟩ m) :
      Event n s { s with mem := m, buf := put s.buf c b }

inductive Run (n : Nat) : State → Prop where
  | init : Run n ⟨fun _ => 0, nilB, out, fun _ _ => False⟩
  | step {s t} : Run n s → Event n s t → Run n t

def DataOnly (b : Buf) := ∀ x ∈ b, x.1 ≠ 0

inductive Safe (n : Nat) : State → Prop where
  | idle {m : Mem} {h : Held} : m 0 = 0 → Account n m h → Safe n ⟨m,nilB,out,h⟩
  | locked {m : Mem} {h : Held} {i : Nat} {b : Buf} : m 0 = 1 → DataOnly b → Account n (readB b m) h →
      Safe n ⟨m,put nilB i b,put out i true,h⟩
  | releasing {m : Mem} {h : Held} {i : Nat} {b : Buf} : m 0 = 1 → DataOnly b → Account n (readB b m) h →
      Safe n ⟨m,put nilB i (b ++ [(0,0)]),out,h⟩

theorem forward (b : Buf) (m : Mem) (a v : Nat) :
    readB (b ++ [(a,v)]) m = upd (readB b m) a v := by
  funext x; by_cases e : a = x
  · subst x; simp [readB, List.foldl_append, upd]
  · simp [readB, List.foldl_append, upd, e, Ne.symm e]

theorem drain_view (b : Buf) (m : Mem) (a v : Nat) :
    readB ((a,v)::b) m = readB b (upd m a v) := by
  rw [← List.reverse_reverse b]
  generalize b.reverse = xs
  induction xs with
  | nil => funext x; by_cases e : a = x
           · subst x; simp [readB,upd]
           · simp [readB,upd,e,Ne.symm e]
  | cons x xs ih =>
    rw [List.reverse_cons]
    cases x; rw [← List.cons_append, forward, forward, ih]

theorem Account.lock (p : Account n m h) (v : Nat) : Account n (upd m 0 v) h := by
  refine ⟨p.bound,p.valid,p.unique,?_⟩
  intro g; simpa [bit, upd] using p.exactBits g

private theorem extend {b : Buf} (d : DataOnly b) (nz : a ≠ 0) (v : Nat) :
    DataOnly (b ++ [(a,v)]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact d x hx
  · rw [List.mem_singleton.mp hx]; exact nz

private theorem headEq {i j a v b w} (eq : put nilB j w i = (a,v) :: b) :
    i = j ∧ w = (a,v) :: b := by
  unfold put nilB at eq; split at eq <;> simp_all

private theorem cas_ok {b m m'} (cas : exec1 (.cmpxchg 3 0 0 1) (regs 0) b m =
    some (upd (regs 0) 3 0, [], m')) : m 0 = 0 ∧ m' = upd m 0 1 := by
  cases b <;> simp [exec1, regs] at cas
  have eq := congrFun cas.1 3
  simp [upd] at eq
  exact ⟨eq, by simpa [eq] using cas.2.symm⟩

private theorem flush_ok {b m b' m'} (fl : TStep ⟨[], regs 0, b⟩ m ⟨[], regs 0, b'⟩ m') :
    ∃ a v, b = (a,v) :: b' ∧ m' = upd m a v := by
  cases fl; exact ⟨_, _, rfl, rfl⟩

theorem Safe.step {s t} (inv : Safe n s) (ev : Event n s t) : Safe n t := by
  cases ev with
  | acq c m' cas =>
    obtain ⟨z, rfl⟩ := cas_ok cas
    cases inv with
    | idle l p =>
      have q := Safe.locked (i := c) (b := []) (m := upd _ 0 1) rfl
        (by simp [DataOnly]) (p.lock 1)
      simpa using q
    | _ => simp_all
  | issue c w g addr val lock ok =>
    cases inv <;> simp [out, put] at lock
    subst c
    rename_i j b l d p
    simp [view] at ok
    obtain ⟨nz,_,q⟩ := p.issue j w ok
    simp [write]
    exact .locked l (extend d nz _) (by rw [forward]; exact q)
  | contiguous c count endPage lock ok =>
    cases inv <;> simp [out, put] at lock
    subst c
    rename_i j b l d p
    simp [view] at ok
    simp [write,view]
    exact .locked l (extend d (by decide : 1 ≠ 0) _) (by
      rw [forward]; exact (p.carved j count ok).2.2)
  | give c g lock own ok =>
    cases inv <;> simp [out, put] at lock
    subst c
    rename_i l d p
    simp [write,view]
    exact .locked l (extend d (lock_ne _) _) (by rw [forward]; exact (p.give own).2.2)
  | drop c lock =>
    cases inv <;> simp [out, put] at lock
    subst c
    rename_i l d p
    simp [write]; exact .releasing l d p
  | drain c b m' fl =>
    obtain ⟨a,v,eq,rfl⟩ := flush_ok fl
    cases inv <;> simp only at eq
    · contradiction
    · rename_i l d p
      obtain ⟨rfl,rfl⟩ := headEq eq
      simp only [overwrite]
      rw [drain_view] at p
      have nz : a ≠ 0 := d (a,v) List.mem_cons_self
      exact .locked (by simp [upd,Ne.symm nz,l]) (fun x hx => d x (List.mem_cons_of_mem _ hx)) p
    · rename_i m h j bs l d p
      obtain ⟨rfl,e⟩ := headEq eq
      simp only [overwrite]
      cases bs with
      | nil =>
        simp at e
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
        simp; exact .idle rfl (Account.lock (m := m) p 0)
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        rw [drain_view] at p
        have nz : a ≠ 0 := d (a,v) List.mem_cons_self
        exact .releasing (by simp [upd,Ne.symm nz,l]) (fun y hy => d y (List.mem_cons_of_mem _ hy)) p

variable {s t : State}

theorem Run.safe (r : Run n s) : Safe n s := by
  induction r with
  | init =>
    apply Safe.idle rfl
    constructor <;> simp [bit]
  | step _ ev ih => exact ih.step ev

theorem mutex (r : Run n s) {j} (x : s.inside i) (y : s.inside j) : i = j := by
  cases r.safe <;> simp [out, put] at x y <;> exact x.trans y.symm

theorem holder_view (r : Run n s) (l : s.inside i) : Account n (view s i) s.held := by
  cases r.safe <;> simp [out, put] at l
  subst i; simp [view]; assumption

/-- While scanning, even a drain of an earlier queued update cannot change
what any load sees. A different CPU has no pending projected writes. -/
theorem scan_stable (r : Run n s) (l : s.inside i) {c b m'}
    (fl : TStep ⟨[], regs 0, s.buf c⟩ s.mem ⟨[], regs 0, b⟩ m') :
    c = i ∧ view s i = readB b m' := by
  obtain ⟨addr,val,eq,rfl⟩ := flush_ok fl
  cases r.safe <;> simp [out,put] at l
  subst i
  obtain ⟨rfl,rfl⟩ := headEq eq
  simp [view,drain_view]

theorem no_double_issue (r : Run n s) (l : s.inside i) {w}
    (ok : alloc n w (view s i) = some (f,a,v)) : ∀ j, ¬s.held j f :=
  ((holder_view r l).issue i w ok).2.1

theorem unique_owner (r : Run n s) {j} (x : s.held i f) (y : s.held j f) : i = j := by
  cases r.safe <;> rename_i p <;> exact p.unique i j f x y

theorem return_accepted (r : Run n s) (l : s.inside i) (own : s.held i f) :
    f < view s i 1 ∧ release n (view s i) f := by
  have g := (holder_view r l).give own
  exact ⟨g.1,g.2.1⟩

theorem double_free_refused (m : Mem) (f : Nat) :
    release n (upd m (slot f) (mark m f)) f = false := by
  simp [release, (mark_bit m f f).mpr (.inr rfl)]

theorem published (r : Run n s) (z : s.mem 0 = 0) : Account n s.mem s.held := by
  cases r.safe with
  | idle _ p => exact p
  | _ => simp_all

theorem no_leak (r : Run n s) (z : s.mem 0 = 0) (done : ∀ j g, ¬s.held j g)
    (lt : f < n) : bit s.mem f ∨ (s.mem 1 ≤ f ∧ f < n) := by
  rw [(published r z).exactBits]
  exact (Nat.lt_or_ge f (s.mem 1)).imp (fun e => ⟨e,fun j => done j f⟩) (fun e => ⟨e,lt⟩)

/-- The shared transition is a hardware step, with private operands supplied
by Event. Extra reads from the stable holder view use `load_exec`. -/
theorem Event.realized (e : Event n s t) :
    ∃ c, (∀ j, j ≠ c → t.buf j = s.buf j) ∧
      ∃ p r r', TStep ⟨p,r,s.buf c⟩ s.mem ⟨[],r',t.buf c⟩ t.mem := by
  cases e with
  | acq c m cas =>
    exact ⟨c, fun _ _ => rfl, [.cmpxchg 3 0 0 1], regs 0, upd (regs 0) 3 0,
      .exec (by cases h : s.buf c <;> simp [h, exec1] at cas ⊢ <;> exact cas)⟩
  | drain c b m fl => exact ⟨c,fun j ne => by simp [put,ne],[],regs 0,regs 0,by simpa using fl⟩
  | issue c w g addr val _ _ =>
    exact ⟨c,fun j ne => by simp [write,put,ne],_,_,_,.exec (store_exec s c addr val)⟩
  | contiguous c _ endPage _ _ =>
    exact ⟨c,fun j ne => by simp [write,put,ne],_,_,_,.exec (store_exec s c 1 endPage)⟩
  | give c g _ _ _ =>
    exact ⟨c,fun j ne => by simp [write,put,ne],_,_,_,
      .exec (store_exec s c (slot g) (mark (view s c) g))⟩
  | drop c _ => exact ⟨c,fun j ne => by simp [write,put,ne],_,_,_,.exec (store_exec s c 0 0)⟩

/-- A 65-page carve and return from the second word both queued ahead of
unlock, then the returned page recycled by CPU 1. CPU 0 retains page 63. -/
theorem recycle_observed : ∃ s, Run 65 s ∧ s.held 1 64 ∧ ¬s.held 0 64 ∧ s.held 0 63 := by
  have a := Run.init (n := 65)
  have b := a.step (.acq _ 0 _ rfl)
  have c := b.step (.contiguous _ 0 65 65 rfl rfl)
  have d := c.step (.give _ 0 64 rfl (.inr ⟨rfl,by decide,by decide⟩) ⟨by decide,rfl⟩)
  have e := d.step (.drop _ 0 rfl)
  have x := e.step (.drain _ 0 _ _ .flush)
  have y := x.step (.drain _ 0 _ _ .flush)
  have z := y.step (.drain _ 0 _ _ .flush)
  have k := z.step (.acq _ 1 _ rfl)
  have l := k.step (.issue _ 1 0 64 3 0 rfl rfl)
  exact ⟨_,l,.inr ⟨rfl,rfl⟩,
    fun h => absurd (unique_owner l h (.inr ⟨rfl,rfl⟩) (j := 1)) (by decide),
    .inl ⟨.inr ⟨rfl,by decide,by decide⟩,by decide⟩⟩

end FormLang.Sys.Tso.Pool
