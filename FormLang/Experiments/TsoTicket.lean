import FormLang.Sys.Tso

/-!
# Ticket spinlock under x86-TSO: mutual exclusion and fair progress (G8)

`n` CPUs share two words of `Tso` memory, `next` at address 0 and `owner` at
address 1, and each CPU has a `Tso` FIFO store buffer. Every CPU runs

```
loop:  my := lock xadd [next], 1        -- pc 0 (locked: needs an empty buffer)
spin:  if load [owner] = my goto cs     -- pc 1 (load with store forwarding)
       goto spin
cs:    mov [owner], my + 1              -- pc 2 (plain store, into the buffer)
       goto loop
```

as in Linux's x86 ticket lock, whose unlock is an unlocked store. The release
store stays in the buffer until a flush step. The critical section is the
state `pc = 2`, so the model assumes it finishes, and the next lock attempt
is the next `exec`. The kernel's P3 scheduler lock needs the same assumption.

Steps are the `Tso` steps: `exec_xadd`, `exec_spin`, `exec_release` show each
`exec` is `Tso.exec1` of the matching `TOp`, and a flush is `TStep.flush`.
Loops are modelled with a program counter because `Tso.ofStmt` only lowers
straight-line code (gap row in the report).

## Proved

* `inv_reach`, `mutex`: no reachable state has two CPUs in the critical
  section, for every `n` and every interleaving and flush schedule.
* `progress`: on any run whose scheduler is fair (every CPU's `exec` and
  every buffer's `flush` are chosen infinitely often), a CPU spinning at
  `pc = 1` eventually enters the critical section (starvation freedom).
* `xadd_needed`: mutant with a plain load and store instead of
  `lock xadd` gives two CPUs the same ticket and both enter.
-/

namespace FormLang.Experiments.TsoTicket
open FormLang.Sys.Tso Isa

structure Cpu where
  pc : Nat := 0
  my : Nat := 0
  buf : List (Nat × Nat) := []

structure S (n : Nat) where
  cpu : Fin n → Cpu
  mem : Nat → Nat

def setc {n} (f : Fin n → Cpu) (i : Fin n) (c : Cpu) : Fin n → Cpu :=
  fun j => if j = i then c else f j

@[simp] theorem setc_same {n} (f : Fin n → Cpu) (i c) : setc f i c i = c := by simp [setc]
@[simp] theorem setc_other {n} (f : Fin n → Cpu) (i j : Fin n) (c) (h : j ≠ i) :
    setc f i c j = f j := by simp [setc, h]

inductive Act (n : Nat) where
  | exec (i : Fin n)
  | flush (i : Fin n)
deriving DecidableEq

def exec {n} (s : S n) (i : Fin n) : S n :=
  let c := s.cpu i
  if c.pc = 0 then
    if c.buf = [] then ⟨setc s.cpu i { c with pc := 1, my := s.mem 0 }, upd s.mem 0 (s.mem 0 + 1)⟩
    else s
  else if c.pc = 1 then
    if readB c.buf s.mem 1 = c.my then ⟨setc s.cpu i { c with pc := 2 }, s.mem⟩ else s
  else if c.pc = 2 then
    ⟨setc s.cpu i { c with pc := 0, buf := c.buf ++ [(1, c.my + 1)] }, s.mem⟩
  else s

def flush {n} (s : S n) (i : Fin n) : S n :=
  match (s.cpu i).buf with
  | (a, v) :: rest => ⟨setc s.cpu i { s.cpu i with buf := rest }, upd s.mem a v⟩
  | [] => s

/-- One scheduled action; a disabled action stutters. -/
def step {n} : Act n → S n → S n
  | .exec i, s => exec s i
  | .flush i, s => flush s i

def init (n : Nat) : S n := ⟨fun _ => {}, fun _ => 0⟩

def run {n} (s : S n) (as : List (Act n)) : S n := as.foldl (fun s a => step a s) s

/-! ## Each step is a `Tso` step -/

theorem exec_xadd (r : Nat → Nat) (m : Nat → Nat) (h1 : r 1 = 0) (h2 : r 2 = 1) :
    exec1 (.xadd 0 1 2) r [] m = some (upd r 0 (m 0), [], upd m 0 (m 0 + 1)) := by
  simp [exec1, h1, h2]

theorem exec_spin (r : Nat → Nat) (b m) (h3 : r 3 = 1) :
    exec1 (.basic (.ld 4 3)) r b m = some (upd r 4 (readB b m 1), b, m) := by
  simp [exec1, h3]

theorem exec_release (r : Nat → Nat) (b m) (h3 : r 3 = 1) :
    exec1 (.basic (.st 3 5)) r b m = some (r, b ++ [(1, r 5)], m) := by
  simp [exec1, h3]

theorem flush_tstep (p r a v rest m) :
    TStep ⟨p, r, (a, v) :: rest⟩ m ⟨p, r, rest⟩ (upd m a v) := .flush

/-! ## Invariant -/

def active (c : Cpu) : Prop := c.pc = 1 ∨ c.pc = 2

structure Inv {n} (s : S n) : Prop where
  pc_le : ∀ i, (s.cpu i).pc ≤ 2
  buf_pc : ∀ i, (s.cpu i).pc ≠ 0 → (s.cpu i).buf = []
  buf_val : ∀ i, (s.cpu i).buf = [] ∨ (s.cpu i).buf = [(1, s.mem 1 + 1)]
  pend_uniq : ∀ i j, (s.cpu i).buf ≠ [] → (s.cpu j).buf ≠ [] → i = j
  pend_nocs : ∀ i j, (s.cpu i).buf ≠ [] → (s.cpu j).pc ≠ 2
  cs_owner : ∀ i, (s.cpu i).pc = 2 → (s.cpu i).my = s.mem 1
  tick_uniq : ∀ i j, active (s.cpu i) → active (s.cpu j) → (s.cpu i).my = (s.cpu j).my → i = j
  tick_range : ∀ i, active (s.cpu i) → s.mem 1 ≤ (s.cpu i).my ∧ (s.cpu i).my < s.mem 0
  pend_ahead : ∀ i j, (s.cpu i).buf ≠ [] → active (s.cpu j) → (s.cpu j).my ≠ s.mem 1
  cover : ∀ t, s.mem 1 ≤ t → t < s.mem 0 →
    (∃ i, active (s.cpu i) ∧ (s.cpu i).my = t) ∨ (t = s.mem 1 ∧ ∃ i, (s.cpu i).buf ≠ [])
  own_le : s.mem 1 ≤ s.mem 0
  pend_lt : ∀ i, (s.cpu i).buf ≠ [] → s.mem 1 < s.mem 0

theorem inv_init (n) : Inv (init n) := by
  constructor <;> simp [init, active] <;> omega

theorem upd_ne (m : Nat → Nat) {a b : Nat} (v) (h : b ≠ a) : upd m a v b = m b := by
  simp [upd, h]

theorem inv_exec {n} {s : S n} (I : Inv s) (i : Fin n) : Inv (exec s i) := by
  have := I.pc_le; have := I.buf_pc; have := I.buf_val; have := I.pend_uniq; have := I.pend_nocs
  have := I.cs_owner; have := I.tick_uniq; have := I.tick_range; have := I.pend_ahead
  have := I.cover; have := I.own_le; have := I.pend_lt
  simp only [exec]
  split
  · split
    · constructor <;> simp only [setc, upd, active] at * <;> grind
    · exact I
  split
  · split
    · constructor <;> simp only [setc, active, readB] at * <;> grind
    · exact I
  split
  · constructor <;> simp only [setc, active] at * <;> grind
  · exact I

theorem inv_flush {n} {s : S n} (I : Inv s) (i : Fin n) : Inv (flush s i) := by
  have := I.pc_le; have := I.buf_pc; have := I.buf_val; have := I.pend_uniq; have := I.pend_nocs
  have := I.cs_owner; have := I.tick_uniq; have := I.tick_range; have := I.pend_ahead
  have := I.cover; have := I.own_le; have := I.pend_lt
  simp only [flush]
  rcases I.buf_val i with hb | hb
  · simp only [hb]; exact I
  · simp only [hb]
    constructor <;> simp only [setc, upd, active] at * <;> grind

theorem inv_step {n} {s : S n} (I : Inv s) : ∀ a, Inv (step a s)
  | .exec i => inv_exec I i
  | .flush i => inv_flush I i

theorem inv_run {n} {s : S n} (I : Inv s) : ∀ as, Inv (run s as)
  | [] => I
  | a :: as => inv_run (inv_step I a) as

theorem inv_reach {n} (as : List (Act n)) : Inv (run (init n) as) := inv_run (inv_init n) as

/-- Mutual exclusion: at most one CPU in the critical section, on every run. -/
theorem mutex {n} (as : List (Act n)) (i j : Fin n)
    (hi : ((run (init n) as).cpu i).pc = 2) (hj : ((run (init n) as).cpu j).pc = 2) : i = j := by
  have I := inv_reach as
  exact I.tick_uniq i j (Or.inr hi) (Or.inr hj) (by rw [I.cs_owner i hi, I.cs_owner j hj])

/-! ## Fair progress

An infinite run is a schedule `sch : Nat → Act n` and the states `tr` it
produces. Fairness: every action is scheduled infinitely often. -/

def Fair {n} (sch : Nat → Act n) : Prop := ∀ a k, ∃ k', k ≤ k' ∧ sch k' = a

def Trace {n} (sch : Nat → Act n) (tr : Nat → S n) : Prop := ∀ k, tr (k + 1) = step (sch k) (tr k)

/-- `Q` holds until action `a` fires, and `a` fired from `Q` gives `R`. -/
theorem leads {n} {sch : Nat → Act n} {tr : Nat → S n} (ht : Trace sch tr) (hf : Fair sch)
    (Q R : S n → Prop) (a : Act n) (hQ : ∀ s b, Q s → b ≠ a → Q (step b s))
    (hR : ∀ s, Q s → R (step a s)) (k : Nat) (hk : Q (tr k)) : ∃ k', R (tr k') := by
  obtain ⟨k1, hle, ha⟩ := hf a k
  have : ∀ d k, Q (tr k) → sch (k + d) = a → ∃ k', R (tr k') := by
    intro d; induction d with
    | zero => intro k hq hs; exact ⟨k + 1, by rw [ht, show k = k + 0 from rfl, hs]; exact hR _ hq⟩
    | succ d ih =>
      intro k hq hs
      by_cases e : sch k = a
      · exact ⟨k + 1, by rw [ht, e]; exact hR _ hq⟩
      · exact ih (k + 1) (by rw [ht]; exact hQ _ _ hq e) (by rw [← hs]; congr 1; omega)
  exact this (k1 - k) k hk (by rw [show k + (k1 - k) = k1 by omega]; exact ha)

section progress
variable {n : Nat} (i : Fin n) (t : Nat)

def Wait (s : S n) : Prop := Inv s ∧ (s.cpu i).pc = 1 ∧ (s.cpu i).my = t

def Pend (o : Nat) (p : Fin n) (s : S n) : Prop :=
  Wait i t s ∧ s.mem 1 = o ∧ (s.cpu p).buf = [(1, o + 1)]

def Cs (o : Nat) (h : Fin n) (s : S n) : Prop :=
  Wait i t s ∧ s.mem 1 = o ∧ (s.cpu h).pc = 2 ∧ ∀ k, (s.cpu k).buf = []

def Free (o : Nat) (h : Fin n) (s : S n) : Prop :=
  Wait i t s ∧ s.mem 1 = o ∧ (s.cpu h).pc = 1 ∧ (s.cpu h).my = o ∧
    (∀ k, (s.cpu k).buf = []) ∧ ∀ k, (s.cpu k).pc ≠ 2

/-- Fields of CPU `k` change only by an action of `k`. -/
theorem cpu_frame {s : S n} (a : Act n) (k : Fin n)
    (h : a ≠ .exec k) (h' : a ≠ .flush k) : (step a s).cpu k = s.cpu k := by
  cases a with
  | exec j =>
    have : k ≠ j := by rintro rfl; exact h rfl
    simp only [step, exec]; split <;> (try split) <;> (try split) <;> (try split) <;> simp [this]
  | flush j =>
    have : k ≠ j := by rintro rfl; exact h' rfl
    simp only [step, flush]; split <;> simp [this]

theorem mem1_exec (s : S n) (j : Fin n) : (exec s j).mem 1 = s.mem 1 := by
  simp only [exec]; split <;> (try split) <;> (try split) <;> (try split) <;> simp [upd]

theorem flush_empty (s : S n) (j : Fin n) (h : (s.cpu j).buf = []) : flush s j = s := by
  simp [flush, h]

/-- In `Wait` with `owner ≠ t`, CPU `i` keeps spinning whatever happens. -/
theorem wait_step {s : S n} (w : Wait i t s) (ne : s.mem 1 ≠ t) (b : Act n) : Wait i t (step b s) := by
  refine ⟨inv_step w.1 b, ?_⟩
  by_cases e : b = .exec i
  · subst e
    have bi := w.1.buf_pc i (by rw [w.2.1]; omega)
    have : readB (s.cpu i).buf s.mem 1 ≠ t := by simp [bi, readB]; omega
    simp [step, exec, w.2.1, w.2.2, this]
  · by_cases f : b = .flush i
    · subst f
      have bi := w.1.buf_pc i (by rw [w.2.1]; omega)
      simp [step, flush_empty _ _ bi]; exact w.2
    · rw [cpu_frame b i e f]; exact w.2

theorem pend_stable (o : Nat) (p : Fin n) (s : S n) (b : Act n) (q : Pend i t o p s)
    (hb : b ≠ .flush p) : Pend i t o p (step b s) := by
  obtain ⟨w, ho, hp⟩ := q
  have pe : (s.cpu p).buf ≠ [] := by simp [hp]
  have others : ∀ k, k ≠ p → (s.cpu k).buf = [] := by
    intro k hk; by_cases h : (s.cpu k).buf = []
    · exact h
    · exact absurd (w.1.pend_uniq k p h pe) hk
  have hm : ∀ b, b ≠ .flush p → (step b s).mem 1 = s.mem 1 := by
    intro b hb; cases b with
    | exec j => exact mem1_exec s j
    | flush j =>
      have : j ≠ p := by rintro rfl; exact hb rfl
      simp [step, flush_empty _ _ (others j this)]
  have ne : s.mem 1 ≠ t := by
    have := w.1.pend_ahead p i pe (by simp [active, w.2.1]); rw [w.2.2] at this; exact this.symm
  refine ⟨?_, by rw [hm b hb, ho], ?_⟩
  · refine ⟨inv_step w.1 b, ?_⟩
    by_cases e : b = .exec i
    · subst e
      have bi := w.1.buf_pc i (by rw [w.2.1]; omega)
      have : readB (s.cpu i).buf s.mem 1 ≠ t := by simp [bi, readB]; omega
      simp [step, exec, w.2.1, w.2.2, this]
    · by_cases f : b = .flush i
      · subst f
        have bi := w.1.buf_pc i (by rw [w.2.1]; omega)
        simp [step, flush_empty _ _ bi]; exact w.2
      · rw [cpu_frame b i e f]; exact w.2
  · by_cases e : b = .exec p
    · subst e
      have pp : (s.cpu p).pc = 0 := by
        apply Classical.byContradiction; intro h; exact pe (w.1.buf_pc p h)
      simp [step, exec, pp, pe]; exact hp
    · rw [cpu_frame b p e hb]; exact hp

theorem cs_stable (o : Nat) (h : Fin n) (s : S n) (b : Act n) (q : Cs i t o h s)
    (hb : b ≠ .exec h) : Cs i t o h (step b s) := by
  obtain ⟨w, ho, hh, np⟩ := q
  have ne : s.mem 1 ≠ t := by
    intro e
    have hi : i = h := w.1.tick_uniq i h (Or.inl w.2.1) (Or.inr hh)
      (by rw [w.2.2, w.1.cs_owner h hh, e])
    rw [hi] at w; have := w.2.1; omega
  have hm : ∀ b, (step b s).mem 1 = s.mem 1 := by
    intro b; cases b with
    | exec j => exact mem1_exec s j
    | flush j => simp [step, flush_empty _ _ (np j)]
  have flush_id : ∀ j, step (.flush j) s = s := fun j => by simp [step, flush_empty _ _ (np j)]
  refine ⟨wait_step i t w ne b, by rw [hm, ho], ?_, ?_⟩
  · by_cases f : b = .flush h
    · subst f; rw [flush_id]; exact hh
    · rw [cpu_frame b h hb f]; exact hh
  · intro k
    cases b with
    | flush j => rw [flush_id]; exact np k
    | exec j =>
      have jh : j ≠ h := by rintro rfl; exact hb rfl
      have pj : (s.cpu j).pc ≠ 2 := by
        intro pj
        exact jh (w.1.tick_uniq j h (Or.inr pj) (Or.inr hh)
          (by rw [w.1.cs_owner j pj, w.1.cs_owner h hh]))
      by_cases e : k = j
      · subst e
        simp only [step, exec]
        split <;> (try split) <;> (try split) <;> (try split) <;> simp_all
      · rw [cpu_frame (.exec j) k (by simp [Ne.symm e]) (by simp)]; exact np k

theorem free_stable (o : Nat) (h : Fin n) (s : S n) (b : Act n) (q : Free i t o h s)
    (hb : b ≠ .exec h) : Free i t o h (step b s) := by
  obtain ⟨w, ho, hh, hmy, np, nc⟩ := q
  have hm : ∀ b, (step b s).mem 1 = s.mem 1 := by
    intro b; cases b with
    | exec j => exact mem1_exec s j
    | flush j => simp [step, flush_empty _ _ (np j)]
  have flush_id : ∀ j, step (.flush j) s = s := fun j => by simp [step, flush_empty _ _ (np j)]
  cases b with
  | flush j => rw [flush_id]; exact ⟨w, ho, hh, hmy, np, nc⟩
  | exec j =>
    have jh : j ≠ h := by rintro rfl; exact hb rfl
    have bj := np j
    have hj : (s.cpu j).pc = 0 ∨ (s.cpu j).pc = 1 := by
      have := w.1.pc_le j; have := nc j; omega
    -- the only change: `j` takes a ticket or spins without entering
    have notent : (s.cpu j).pc = 1 → (s.cpu j).my ≠ s.mem 1 := by
      intro pj e
      exact jh (w.1.tick_uniq j h (Or.inl pj) (Or.inl hh) (by rw [e, hmy, ho]))
    have ex : step (.exec j) s = s ∨
        (step (.exec j) s = ⟨setc s.cpu j { s.cpu j with pc := 1, my := s.mem 0 },
          upd s.mem 0 (s.mem 0 + 1)⟩ ∧ (s.cpu j).pc = 0) := by
      rcases hj with pj | pj
      · right; simp [step, exec, pj, bj]
      · left
        have := notent pj
        have : readB (s.cpu j).buf s.mem 1 ≠ (s.cpu j).my := by
          simp [bj, readB]; omega
        simp [step, exec, pj, this]
    rcases ex with ex | ⟨ex, pj⟩
    · rw [ex]; exact ⟨w, ho, hh, hmy, np, nc⟩
    · have ji : j ≠ i := by rintro rfl; rw [w.2.1] at pj; omega
      rw [ex]
      refine ⟨⟨by rw [← ex]; exact inv_step w.1 _, ?_⟩, by rw [← ho]; rfl, ?_, ?_, ?_, ?_⟩
      · simp [setc, Ne.symm ji, w.2.1, w.2.2]
      · simp [Ne.symm jh, hh]
      · simp [Ne.symm jh, hmy]
      · intro k; by_cases e : k = j <;> simp [e, bj, np]
      · intro k; by_cases e : k = j <;> simp [e, nc]

variable {sch : Nat → Act n} {tr : Nat → S n}

theorem prog_pend (ht : Trace sch tr) (hf : Fair sch) (d : Nat)
    (ih : ∀ d' < d, ∀ k, Wait i t (tr k) → t - (tr k).mem 1 ≤ d' → ∃ k', ((tr k').cpu i).pc = 2)
    (k o : Nat) (p : Fin n) (q : Pend i t o p (tr k)) (hd : t - o ≤ d) :
    ∃ k', ((tr k').cpu i).pc = 2 := by
  have hto : o < t := by
    obtain ⟨w, ho, hp⟩ := q
    have pe : (tr k |>.cpu p).buf ≠ [] := by simp [hp]
    have r := w.1.tick_range i (Or.inl w.2.1)
    have a := w.1.pend_ahead p i pe (Or.inl w.2.1)
    rw [w.2.2] at r a; omega
  obtain ⟨k', hk'⟩ := leads ht hf (Pend i t o p) (fun s => Wait i t s ∧ s.mem 1 = o + 1)
    (.flush p) (fun s b q hb => pend_stable i t o p s b q hb)
    (by
      intro s ⟨w, ho, hp⟩
      have pp : (s.cpu p).pc = 0 := by
        apply Classical.byContradiction; intro h; have := w.1.buf_pc p h; simp [hp] at this
      have pi : p ≠ i := by rintro rfl; rw [w.2.1] at pp; omega
      refine ⟨⟨inv_step w.1 _, ?_⟩, ?_⟩
      · simp [step, flush, hp, Ne.symm pi]; exact w.2
      · simp [step, flush, hp, upd])
    k q
  exact ih (t - (o + 1)) (by omega) k' hk'.1 (by rw [hk'.2]; exact Nat.le_refl _)

theorem prog_cs (ht : Trace sch tr) (hf : Fair sch) (d : Nat)
    (ih : ∀ d' < d, ∀ k, Wait i t (tr k) → t - (tr k).mem 1 ≤ d' → ∃ k', ((tr k').cpu i).pc = 2)
    (k o : Nat) (h : Fin n) (q : Cs i t o h (tr k)) (hd : t - o ≤ d) :
    ∃ k', ((tr k').cpu i).pc = 2 := by
  obtain ⟨k', hk'⟩ := leads ht hf (Cs i t o h) (Pend i t o h) (.exec h)
    (fun s b q hb => cs_stable i t o h s b q hb)
    (by
      intro s ⟨w, ho, hh, np⟩
      have hi : h ≠ i := by rintro rfl; rw [w.2.1] at hh; omega
      have my := w.1.cs_owner h hh
      refine ⟨⟨inv_step w.1 _, ?_⟩, by rw [step, mem1_exec, ho], ?_⟩
      · simp [step, exec, hh, Ne.symm hi]; exact w.2
      · simp [step, exec, hh, np, my, ho])
    k q
  exact prog_pend i t ht hf d ih k' o h hk' hd

theorem prog_wait (ht : Trace sch tr) (hf : Fair sch) :
    ∀ d k, Wait i t (tr k) → t - (tr k).mem 1 ≤ d → ∃ k', ((tr k').cpu i).pc = 2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro k w hd
  have I := w.1
  by_cases pend : ∃ p, ((tr k).cpu p).buf ≠ []
  · obtain ⟨p, hp⟩ := pend
    have hv : ((tr k).cpu p).buf = [(1, (tr k).mem 1 + 1)] := by
      rcases I.buf_val p with h | h
      · exact absurd h hp
      · exact h
    exact prog_pend i t ht hf d ih k _ p ⟨w, rfl, hv⟩ hd
  have np : ∀ k', ((tr k).cpu k').buf = [] := by
    intro k'; apply Classical.byContradiction; intro h; exact pend ⟨k', h⟩
  by_cases cs : ∃ h, ((tr k).cpu h).pc = 2
  · obtain ⟨h, hh⟩ := cs
    exact prog_cs i t ht hf d ih k _ h ⟨w, rfl, hh, np⟩ hd
  have nc : ∀ k', ((tr k).cpu k').pc ≠ 2 := by
    intro k' h; exact cs ⟨k', h⟩
  have r := I.tick_range i (Or.inl w.2.1)
  rcases I.cover ((tr k).mem 1) (Nat.le_refl _) (by omega) with ⟨h, ha, hm⟩ | ⟨_, j, hj⟩
  · have hh : ((tr k).cpu h).pc = 1 := by
      rcases ha with x | x
      · exact x
      · exact absurd x (nc h)
    obtain ⟨k', hk'⟩ := leads ht hf (Free i t ((tr k).mem 1) h)
      (fun s => (s.cpu i).pc = 2 ∨ Cs i t ((tr k).mem 1) h s) (.exec h)
      (fun s b q hb => free_stable i t _ h s b q hb)
      (by
        intro s ⟨w', ho, hh', hmy, np', nc'⟩
        have en : readB (s.cpu h).buf s.mem 1 = (s.cpu h).my := by simp [np', readB, hmy, ho]
        by_cases hi : h = i
        · subst hi; left; simp [step, exec, hh', en]
        · right
          refine ⟨⟨inv_step w'.1 _, ?_⟩, by rw [step, mem1_exec, ho], ?_, ?_⟩
          · simp [step, exec, hh', en, Ne.symm hi]; exact w'.2
          · simp [step, exec, hh', en]
          · intro k; simp [step, exec, hh', en]
            by_cases e : k = h <;> simp [e, np'])
      k ⟨w, rfl, hh, hm, np, nc⟩
    rcases hk' with done | c
    · exact ⟨k', done⟩
    · exact prog_cs i t ht hf d ih k' _ h c hd
  · exact absurd (np j) hj

end progress

/-- Starvation freedom: on a fair run from `init`, every CPU that reaches the
spin loop later enters the critical section. -/
theorem progress {n} {sch : Nat → Act n} {tr : Nat → S n} (h0 : tr 0 = init n)
    (ht : Trace sch tr) (hf : Fair sch) (i : Fin n) (k : Nat) (hk : ((tr k).cpu i).pc = 1) :
    ∃ k', ((tr k').cpu i).pc = 2 := by
  have I : Inv (tr k) := by
    have : ∀ k, ∃ as, tr k = run (init n) as := by
      intro k; induction k with
      | zero => exact ⟨[], h0⟩
      | succ k ih =>
        obtain ⟨as, e⟩ := ih
        refine ⟨as ++ [sch k], ?_⟩
        rw [ht, e]; simp [run, List.foldl_append]
    obtain ⟨as, e⟩ := this k; rw [e]; exact inv_reach as
  exact prog_wait i ((tr k).cpu i).my ht hf _ k ⟨I, hk, rfl⟩ (Nat.le_refl _)

/-! ## Mutant: ticket taken with a plain load and store

`pc 0` loads `next` into `my`, `pc 3` stores `my + 1` to `next` (buffered),
then spins. Two CPUs can read the same ticket and both enter. -/

def execNA {n} (s : S n) (i : Fin n) : S n :=
  let c := s.cpu i
  if c.pc = 0 then
    if c.buf = [] then ⟨setc s.cpu i { c with pc := 3, my := readB c.buf s.mem 0 }, s.mem⟩ else s
  else if c.pc = 3 then
    ⟨setc s.cpu i { c with pc := 1, buf := c.buf ++ [(0, c.my + 1)] }, s.mem⟩
  else exec s i

def stepNA {n} : Act n → S n → S n
  | .exec i, s => execNA s i
  | .flush i, s => flush s i

def runNA {n} (s : S n) (as : List (Act n)) : S n := as.foldl (fun s a => stepNA a s) s

theorem xadd_needed :
    let s := runNA (init 2) [.exec 0, .exec 1, .exec 0, .exec 1, .exec 0, .exec 1]
    (s.cpu 0).pc = 2 ∧ (s.cpu 1).pc = 2 := by
  decide

end FormLang.Experiments.TsoTicket
