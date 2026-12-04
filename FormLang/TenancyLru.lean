/-!
# Associative cache with LRU replacement

One `w`-way set with LRU replacement (state: list of resident lines, most recent
first), shared by all tenants; one memory with addresses owned by tenants.

* `flush_ni`: the flushing switch is noninterfering with timing included.
* `lru_leaks`: without a flush, associativity does not help: a 2-way LRU set leaks
  (prime + probe).
* `lru_flush_necessary`: any noninterfering memory-free switch flushes, for any
  associativity `w > 0`, as soon as one tenant owns `w` addresses other than a line of
  another tenant (it can evict every way).
* `waypart_ni`: way partitioning (each tenant its own LRU ways) is noninterfering
  with no switch code: price 0.
-/

namespace FormLang.Tenancy.Lru

structure C where
  instr : Nat
  miss : Nat
  flush : Nat
deriving DecidableEq, Repr

instance : Add C := ⟨fun a b => ⟨a.instr + b.instr, a.miss + b.miss, a.flush + b.flush⟩⟩
instance : OfNat C 0 := ⟨⟨0, 0, 0⟩⟩

@[simp] theorem add_miss (a b : C) : (a + b).miss = a.miss + b.miss := rfl

inductive I | ld (a : Nat) | fc | nop
deriving DecidableEq

structure S where
  mem : Nat → Nat
  c : List Nat

variable (w : Nat)

def touch (a : Nat) (l : List Nat) : List Nat := (a :: l.erase a).take w

def ex1 : I → S → S × C
  | .ld a, s => (⟨s.mem, touch w a s.c⟩, ⟨1, if a ∈ s.c then 0 else 1, 0⟩)
  | .fc, s => (⟨s.mem, []⟩, ⟨1, 0, 1⟩)
  | .nop, s => (s, ⟨1, 0, 0⟩)

def exL : List I → S → S × C
  | [], s => (s, 0)
  | i :: is, s => let r := ex1 w i s; let r2 := exL is r.1; (r2.1, r.2 + r2.2)

variable {Tn : Type} [DecidableEq Tn] (own : Nat → Tn)

/-- Tenant step: switch code, then the load (rejected if not owned). -/
def step (pre : List I) (u : Tn) (a : Nat) (s : S) : S × Nat × C :=
  let r := exL w pre s
  if own a = u then let r2 := ex1 w (.ld a) r.1; (r2.1, r.1.mem a, r.2 + r2.2)
  else (r.1, 0, r.2 + ⟨1, 0, 0⟩)

def obs (pre : List I) (u : Tn) : List (Tn × Nat) → S → List (Nat × C)
  | [], _ => []
  | (v, a) :: t, s => let r := step w own pre v a s
    (if v = u then [(r.2.1, r.2.2)] else []) ++ obs pre u t r.1

def purge (u : Tn) (t : List (Tn × Nat)) : List (Tn × Nat) := t.filter (fun p => p.1 = u)

def NI (pre : List I) : Prop := ∀ u t s, obs w own pre u t s = obs w own pre u (purge u t) s

/-- Loads never change memory, so a tenant's results are its memory; the flush
makes cost state independent. -/
theorem flush_ni : NI w own [.fc] := by
  intro u t s
  have key : ∀ t (s s' : S), s.mem = s'.mem → obs w own [.fc] u t s = obs w own [.fc] u (purge u t) s' := by
    intro t
    induction t with
    | nil => intro _ _ _; rfl
    | cons p t ih =>
      intro s s' hm
      obtain ⟨v, a⟩ := p
      by_cases hv : v = u
      · subst hv
        simp only [obs, purge, List.filter_cons, decide_true, ↓reduceIte, List.singleton_append]
        refine List.cons_eq_cons.2 ⟨?_, ?_⟩
        · simp [step, exL, ex1, hm]
        · have := ih (step w own [.fc] v a s).1 (step w own [.fc] v a s').1 (by
            simp only [step, exL, ex1]; split <;> simp [hm])
          exact this
      · simp only [obs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
        exact ih _ _ (by simp only [step, exL, ex1]; split <;> simp [hm])
  exact key t s s rfl

/-- **LRU associativity does not prevent leaks** (2 ways, no flush). -/
theorem lru_leaks : ¬ NI 2 (fun a => decide (a < 10)) [] := by
  intro h
  have := h false [(false, 10), (false, 11), (true, 0), (true, 1), (false, 10)] ⟨fun _ => 0, []⟩
  revert this; decide

/-! ## Flush necessity for any associativity -/

def MemFree (is : List I) : Prop := ∀ i ∈ is, i = .fc ∨ i = .nop

theorem memfree_run : ∀ (is : List I) (s : S), MemFree is → .fc ∉ is →
    (exL w is s).1 = s ∧ (exL w is s).2.miss = 0
  | [], _, _, _ => ⟨rfl, rfl⟩
  | i :: is, s, hm, hf => by
    rcases hm i List.mem_cons_self with rfl | rfl
    · exact absurd List.mem_cons_self hf
    · obtain ⟨h1, h2⟩ := memfree_run is s (fun j hj => hm j (List.mem_cons_of_mem _ hj))
        (fun h => hf (List.mem_cons_of_mem _ h))
      simp only [exL, ex1, add_miss]; exact ⟨h1, by rw [h2]⟩

theorem take_erase (a : Nat) : ∀ (m : Nat) (l : List Nat), a ∉ l.take m → (l.erase a).take m = l.take m
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | m + 1, b :: l, h => by
    have hb : b ≠ a := fun e => h (by simp [e])
    have h' : a ∉ l.take m := fun e => h (by simp [e])
    simp [List.erase_cons, hb.symm, Ne.symm hb, take_erase a m l h', hb]

/-- Lines loaded most-recent-first: `R [a, b, c] l` loads `c`, then `b`, then `a`. -/
def R : List Nat → List Nat → List Nat
  | [], l => l
  | a :: ys, l => touch w a (R ys l)

theorem len_touch (a : Nat) (l : List Nat) : (touch w a l).length ≤ w := by
  simp only [touch, List.length_take]; exact Nat.min_le_left _ _

/-- Loading distinct lines makes them the most recent ones. -/
theorem R_top : ∀ (ys l : List Nat), ys.Nodup → ys.length ≤ w → (R w ys l).take ys.length = ys
  | [], _, _, _ => by simp
  | a :: ys, l, hd, hw => by
    have ha : a ∉ ys := (List.nodup_cons.1 hd).1
    have ih := R_top ys l (List.nodup_cons.1 hd).2 (by simp at hw; omega)
    have hna : a ∉ (R w ys l).take ys.length := by rw [ih]; exact ha
    simp only [R, touch, List.length_cons]
    rw [List.take_take, show min (ys.length + 1) w = ys.length + 1 by simp at hw; omega,
      List.take_succ_cons, take_erase a _ _ hna, ih]

theorem R_len (ys l : List Nat) (hl : l.length ≤ w) : (R w ys l).length ≤ w := by
  cases ys with
  | nil => exact hl
  | cons a ys => exact len_touch w a _

/-- After loading `w` distinct lines other than `y`, `y` is not resident. -/
theorem evicted (y : Nat) (ys l : List Nat) (hl : l.length ≤ w) (hd : ys.Nodup)
    (hlen : ys.length = w) (hy : y ∉ ys) : y ∉ R w ys l := by
  have h1 := R_top w ys l hd (Nat.le_of_eq hlen)
  rw [hlen, List.take_of_length_le (R_len w ys l hl)] at h1
  rw [h1]; exact hy

theorem R_snoc (z : Nat) : ∀ (xs l : List Nat), R w (xs ++ [z]) l = R w xs (touch w z l)
  | [], _ => rfl
  | a :: xs, l => by simp only [List.cons_append, R, R_snoc z xs l]

theorem step_memfree (pre : List I) (hm : MemFree pre) (hf : .fc ∉ pre) (u : Tn) (a : Nat) (s : S)
    (h : own a = u) :
    (step w own pre u a s).1 = ⟨s.mem, touch w a s.c⟩ ∧ (step w own pre u a s).2.1 = s.mem a ∧
    (step w own pre u a s).2.2.miss = if a ∈ s.c then 0 else 1 := by
  obtain ⟨h1, h2⟩ := memfree_run w pre s hm hf
  simp only [step, h, ↓reduceIte, add_miss, h1, h2, ex1]; simp

theorem obs_others (pre : List I) (hm : MemFree pre) (hf : .fc ∉ pre) (A B : Tn) (hAB : A ≠ B)
    (t : List (Tn × Nat)) : ∀ (zs : List Nat) (s : S), (∀ z ∈ zs, own z = A) →
    obs w own pre B (zs.map (fun z => (A, z)) ++ t) s = obs w own pre B t ⟨s.mem, R w zs.reverse s.c⟩
  | [], s, _ => rfl
  | z :: zs, s, h => by
    obtain ⟨e1, -, -⟩ := step_memfree w own pre hm hf A z s (h z List.mem_cons_self)
    simp only [List.map_cons, List.cons_append, obs, hAB, ↓reduceIte, List.nil_append, e1]
    rw [obs_others pre hm hf A B hAB t zs _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [R_snoc]

/-- **The flush is necessary for any associativity.** -/
theorem lru_flush_necessary (pre : List I) (hni : NI w own pre) (hw : 0 < w) (A B : Tn) (hAB : A ≠ B)
    (y : Nat) (hy : own y = B) (ys : List Nat) (hys : ∀ z ∈ ys, own z = A) (hd : ys.Nodup)
    (hlen : ys.length = w) (s : S) (hm : MemFree pre) : .fc ∈ pre := by
  refine Classical.byContradiction fun hf => ?_
  have hyn : y ∉ ys := fun h => hAB ((hys y h).symm.trans hy)
  have e := hni B ((B, y) :: (ys.reverse.map (fun z => (A, z)) ++ [(B, y)])) s
  have hp : purge B ((B, y) :: (ys.reverse.map (fun z => (A, z)) ++ [(B, y)])) = [(B, y), (B, y)] := by
    simp [purge, List.filter_append, hAB]
  rw [hp] at e
  obtain ⟨q1, -, -⟩ := step_memfree w own pre hm hf B y s hy
  simp only [obs, ↓reduceIte, List.singleton_append, q1] at e
  rw [obs_others w own pre hm hf A B hAB _ _ _ (fun z hz => hys z (List.mem_reverse.1 hz)),
    List.reverse_reverse] at e
  simp only [obs, ↓reduceIte, List.singleton_append, List.cons.injEq, true_and, List.append_nil] at e
  have m1 := (step_memfree w own pre hm hf B y ⟨s.mem, R w ys (touch w y s.c)⟩ hy).2.2
  have m2 := (step_memfree w own pre hm hf B y ⟨s.mem, touch w y s.c⟩ hy).2.2
  have ev : y ∉ R w ys (touch w y s.c) := evicted w y ys _ (len_touch w y s.c) hd hlen hyn
  have inn : y ∈ touch w y s.c := by
    simp only [touch]; cases w with
    | zero => omega
    | succ w => simp
  have := congrArg (fun x => x.2.miss) e.1
  simp only at this
  rw [m1, m2] at this
  simp [ev, inn] at this

/-! ## Way partitioning -/

/-- Way-partitioned LRU: each tenant has its own ways. -/
structure PS (Tn : Type) where
  mem : Nat → Nat
  c : Tn → List Nat

def pstep (u : Tn) (a : Nat) (s : PS Tn) : PS Tn × Nat × C :=
  if own a = u then (⟨s.mem, fun v => if v = u then touch w a (s.c u) else s.c v⟩, s.mem a,
    ⟨1, if a ∈ s.c u then 0 else 1, 0⟩)
  else (s, 0, ⟨1, 0, 0⟩)

def pobs (u : Tn) : List (Tn × Nat) → PS Tn → List (Nat × C)
  | [], _ => []
  | (v, a) :: t, s => let r := pstep w own v a s
    (if v = u then [(r.2.1, r.2.2)] else []) ++ pobs u t r.1

/-- **Way partitioning is noninterfering with no switch code** (price 0). -/
theorem waypart_ni (u : Tn) (t : List (Tn × Nat)) (s : PS Tn) :
    pobs w own u t s = pobs w own u (purge u t) s := by
  have key : ∀ t (s s' : PS Tn), s.mem = s'.mem → s.c u = s'.c u →
      pobs w own u t s = pobs w own u (purge u t) s' := by
    intro t
    induction t with
    | nil => intro _ _ _ _; rfl
    | cons p t ih =>
      intro s s' hm hc
      obtain ⟨v, a⟩ := p
      by_cases hv : v = u
      · subst hv
        simp only [pobs, purge, List.filter_cons, decide_true, ↓reduceIte, List.singleton_append]
        refine List.cons_eq_cons.2 ⟨?_, ih _ _ ?_ ?_⟩
        · simp only [pstep]; split <;> simp [hm, hc]
        · simp only [pstep]; split <;> simp [hm]
        · simp only [pstep]; split <;> simp [hc]
      · simp only [pobs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
        refine ih _ _ ?_ ?_
        · simp only [pstep]; split <;> simp [hm]
        · simp only [pstep]; split <;> simp [hc, Ne.symm hv]
  exact key t s s rfl rfl

end FormLang.Tenancy.Lru
