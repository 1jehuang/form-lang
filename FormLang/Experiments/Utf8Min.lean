import Std

/-! Minimum width of simdutf's three-nibble AND classifier. Each output bit
is an arbitrary Cartesian product. Only nonzero and the distinguished
TWO_CONTS bit are observable, not the identities of the other errors. -/
namespace FormLang.Utf8Min

abbrev Nibble := Fin 16
structure Point where
  hi : Nibble
  lo : Nibble
  cur : Nibble

structure Tables (n : Nat) where
  hi : Nibble → Fin n → Bool
  lo : Nibble → Fin n → Bool
  cur : Nibble → Fin n → Bool

def Tables.hit {n} (t : Tables n) (p : Point) (b : Fin n) : Prop :=
  t.hi p.hi b = true ∧ t.lo p.lo b = true ∧ t.cur p.cur b = true

private def bits (a : Array Nat) (x : Nibble) (b : Fin 8) : Bool :=
  (a[x.val]!).testBit b.val

-- simdutf.cpp arm64 check_special_cases, masks in nibble order.
def reference : Tables 8 where
  hi := bits #[2,2,2,2,2,2,2,2,128,128,128,128,33,1,21,73]
  lo := bits #[231,163,131,131,139,203,203,203,203,203,203,203,203,219,203,203]
  cur := bits #[1,1,1,1,1,1,1,1,230,174,186,186,1,1,1,1]

def flagged (p : Point) : Prop := ∃ b, reference.hit p b

def Correct {n} (t : Tables n) (d : Fin n) : Prop :=
  (∀ p, (∃ b, t.hit p b) ↔ flagged p) ∧
  (∀ p, t.hit p d ↔ reference.hit p 7)

theorem attainable : Correct reference 7 := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

private def point (i : Fin 8) : Point :=
  (#[⟨13,2,0⟩, ⟨0,2,8⟩, ⟨14,0,9⟩, ⟨15,4,9⟩,
     ⟨14,13,10⟩, ⟨12,1,8⟩, ⟨15,0,8⟩, ⟨8,2,8⟩] : Array Point)[i.val]'(by exact i.isLt)

private instance (p : Point) (b : Fin 8) : Decidable (reference.hit p b) := by
  unfold Tables.hit; infer_instance
private instance (p : Point) : Decidable (flagged p) := by
  unfold flagged; infer_instance

private theorem positive : ∀ i, reference.hit (point i) i := by decide

-- A common bit forces all six mixed points to be flagged as well.
private def mixes (p q : Point) : Prop :=
  flagged ⟨q.hi,p.lo,p.cur⟩ ∧ flagged ⟨p.hi,q.lo,p.cur⟩ ∧ flagged ⟨p.hi,p.lo,q.cur⟩
private instance (p q : Point) : Decidable (mixes p q) := by unfold mixes; infer_instance

private theorem separate : ∀ i j : Fin 8, mixes (point i) (point j) →
    mixes (point j) (point i) → (i = 7 → reference.hit (point j) 7) →
    (j = 7 → reference.hit (point i) 7) → i = j := by decide +kernel

private theorem mixed {n} {t : Tables n} {d} (h : Correct t d) {p q b}
    (a : t.hit p b) (c : t.hit q b) : mixes p q :=
  ⟨(h.1 _).mp ⟨b,c.1,a.2⟩, (h.1 _).mp ⟨b,a.1,c.2.1,a.2.2⟩,
    (h.1 _).mp ⟨b,a.1,a.2.1,c.2.2⟩⟩

theorem minimum {n} {t : Tables n} {d} (h : Correct t d) : 8 ≤ n := by
  have pick (i : Fin 8) : ∃ b, t.hit (point i) b ∧ (i = 7 → b = d) := by
    by_cases e : i = 7
    · subst i; exact ⟨d, (h.2 _).mpr (positive 7), fun _ => rfl⟩
    obtain ⟨b,hb⟩ := (h.1 _).mpr ⟨i, positive i⟩
    exact ⟨b,hb,fun eq => (e eq).elim⟩
  let f := fun i => Classical.choose (pick i)
  have spec (i) : t.hit (point i) (f i) ∧ (i = 7 → f i = d) := Classical.choose_spec (pick i)
  have inj (i j) (e : f i = f j) : i = j := by
    have a := (spec i).1
    have c := (spec j).1
    rw [← e] at c
    exact separate i j (mixed h a c) (mixed h c a)
      (fun ei => (h.2 _).mp ((spec i).2 ei ▸ c))
      (fun ej => (h.2 _).mp ((e.trans ((spec j).2 ej)) ▸ a))
  have nd : ((List.finRange 8).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange 8).imp (fun ne eq => ne (inj _ _ eq)))
  simpa using nd.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)

end FormLang.Utf8Min
