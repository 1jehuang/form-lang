/-!
# Mixed aware/unaware threads in one address space with deferred flush

One page, one PTE writable bit, one per-thread (per-core) TLB entry caching it. Aware
threads may `mprotect` with a deferred shootdown; Linux semantics is immediate.

* `naive_deferral_breaks`: if the shootdown is simply skipped, an unaware thread
  writes successfully after `mprotect(RO)`, which Linux forbids.
* `mixed_unaware_linux`: the kernel that records a pending shootdown and performs it
  before any unaware thread's access gives every unaware thread exactly its Linux
  results, under any interleaving with aware threads.
* `aware_only_no_shootdown`: a trace of aware threads alone pays no shootdown.
-/

namespace FormLang.Tenancy.Mixed

inductive Op | ro | rw | roDeferred | write

variable {Th : Type} [DecidableEq Th] (aware : Th → Bool)

structure S (Th : Type) where
  pte : Bool
  tlb : Th → Option Bool
  pending : Bool

/-- Linux reference: only the PTE; every write sees it. -/
def lstep : Op → Bool → Bool × Bool
  | .ro, _ => (true, false) | .rw, _ => (true, true)
  | .roDeferred, _ => (true, false) | .write, p => (p, p)

/-- Hardware step. `lazy` selects the kernel that shoots down before unaware access;
returns new state, result, and number of shootdowns. -/
def hstep (lazy : Bool) (th : Th) : Op → S Th → S Th × Bool × Nat
  | .ro, s => (⟨false, fun _ => none, s.pending⟩, true, 1)
  | .rw, s => (⟨true, fun _ => none, s.pending⟩, true, 1)
  | .roDeferred, s =>
    if aware th then (⟨false, fun t => if t = th then none else s.tlb t, true⟩, true, 0)
    else (⟨false, fun _ => none, s.pending⟩, true, 1)
  | .write, s =>
    let (s1, n) : S Th × Nat :=
      if lazy && s.pending && !aware th then (⟨s.pte, fun _ => none, false⟩, 1) else (s, 0)
    let p := (s1.tlb th).getD s1.pte
    (⟨s1.pte, fun t => if t = th then some p else s1.tlb t, s1.pending⟩, p, n)

def hobs (lazy : Bool) (u : Th) : List (Th × Op) → S Th → List Bool
  | [], _ => []
  | (v, o) :: t, s =>
    let r := hstep aware lazy v o s
    (if v = u then [r.2.1] else []) ++ hobs lazy u t r.1

def lobs (u : Th) : List (Th × Op) → Bool → List Bool
  | [], _ => []
  | (v, o) :: t, p => (if v = u then [(lstep o p).1] else []) ++ lobs u t (lstep o p).2

def shoot (lazy : Bool) : List (Th × Op) → S Th → Nat
  | [], _ => 0
  | (v, o) :: t, s => (hstep aware lazy v o s).2.2 + shoot lazy t (hstep aware lazy v o s).1

/-- Invariant: an unaware thread's TLB entry is absent or current unless a shootdown
is pending. -/
def Inv (s : S Th) : Prop := ∀ t, aware t = false → s.tlb t = none ∨ s.tlb t = some s.pte ∨ s.pending = true

theorem inv_step (th : Th) (o : Op) (s : S Th) (h : Inv aware s) :
    Inv aware (hstep aware true th o s).1 ∧ (hstep aware true th o s).1.pte = (lstep o s.pte).2 ∧
    (aware th = false → (hstep aware true th o s).2.1 = (lstep o s.pte).1) := by
  cases o with
  | ro => exact ⟨fun _ _ => Or.inl rfl, rfl, fun _ => rfl⟩
  | rw => exact ⟨fun _ _ => Or.inl rfl, rfl, fun _ => rfl⟩
  | roDeferred =>
    by_cases ha : aware th = true
    · simp only [hstep, ha, ↓reduceIte, lstep]
      exact ⟨fun _ _ => Or.inr (Or.inr rfl), by simp, fun h => by simp_all⟩
    · simp only [hstep, ha, lstep]; exact ⟨fun _ _ => Or.inl rfl, rfl, fun _ => rfl⟩
  | write =>
    by_cases ha : aware th = true
    · by_cases hp : s.pending = true
      · simp only [hstep, ha, hp, lstep]
        refine ⟨fun t _ => Or.inr (Or.inr ?_), rfl, fun h => by simp_all⟩; exact hp
      · simp only [hstep, ha, hp, lstep]
        refine ⟨fun t ht => ?_, rfl, fun h => by simp_all⟩
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        by_cases e : t = th
        · subst e; simp_all
        · simp only [e, ↓reduceIte]; exact h t ht
    · have ha' : aware th = false := by simpa using ha
      by_cases hp : s.pending = true
      · simp [hstep, ha', hp, lstep, Inv]
        intro t _; by_cases e : t = th <;> simp [e]
      · have hp' : s.pending = false := by simpa using hp
        have hth : (s.tlb th).getD s.pte = s.pte := by
          rcases h th ha' with e | e | e
          · simp [e]
          · simp [e]
          · simp_all
        simp only [hstep, ha', hp', lstep, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hth]
        refine ⟨fun t ht => ?_, rfl, fun _ => by simp [hth]⟩
        by_cases e : t = th
        · subst e; simp [hth]
        · simp only [e, ↓reduceIte]; exact h t ht

/-- **Unaware threads see Linux.** -/
theorem mixed_unaware_linux (u : Th) (hu : aware u = false) (t : List (Th × Op)) (s : S Th)
    (h : Inv aware s) : hobs aware true u t s = lobs u t s.pte := by
  induction t generalizing s with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨v, o⟩ := p
    obtain ⟨h1, h2, h3⟩ := inv_step aware v o s h
    simp only [hobs, lobs, ← h2, ih _ h1]
    by_cases e : v = u
    · subst e; rw [h3 hu]
    · simp [e]

def init (Th : Type) (p : Bool) : S Th := ⟨p, fun _ => none, false⟩

theorem init_inv (p : Bool) : Inv aware (init Th p) := fun _ _ => Or.inl rfl

/-- **Naive deferral is observable**: thread `false` unaware, `true` aware. -/
theorem naive_deferral_breaks :
    let aw : Bool → Bool := id
    let t : List (Bool × Op) := [(false, .write), (true, .roDeferred), (false, .write)]
    hobs aw false false t (init Bool true) ≠ lobs false t true := by decide

/-- **Aware-only traces never shoot down** on deferred mprotect and writes. -/
theorem aware_only_no_shootdown (t : List (Th × Op))
    (h : ∀ p ∈ t, aware p.1 = true ∧ (p.2 = .roDeferred ∨ p.2 = .write)) (s : S Th) :
    shoot aware true t s = 0 := by
  induction t generalizing s with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨v, o⟩ := p
    obtain ⟨ha, ho⟩ := h _ List.mem_cons_self
    simp only [shoot, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rcases ho with rfl | rfl <;> simp [hstep, ha]

end FormLang.Tenancy.Mixed
