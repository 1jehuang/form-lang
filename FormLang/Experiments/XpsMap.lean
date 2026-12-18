import FormLang.Experiments.XpsPage

/-! Reference for the unordered snapshot in scripts/xps/Map.form. A page
list is a specification only: the implementation accumulates a count and
minimum, never allocates or dereferences any described page. -/
namespace FormLang.Experiments.XpsPage

def Span.members (s : Span) : List Nat := List.range' s.first s.pages

theorem Span.contains {p : Nat} {s : Span} :
    p ∈ s.members ↔ s.first ≤ p ∧ p < s.first + s.pages := by
  simp only [members, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨p - s.first, by omega, by omega⟩

theorem contains {p : Nat} {d : Row} : p ∈ (choose d).members ↔ d.admits p :=
  Span.contains.trans (exact d p)

def Row.apart (a b : Row) : Prop :=
  a.first + a.pages ≤ b.first ∨ b.first + b.pages ≤ a.first

/-- The two branches that continue the inner scan, whether or not
one of the rows would itself yield an empty span. -/
theorem no_overlap (a b : Row) (ha : a.valid) (hb : b.valid) :
    a.apart b ↔ ¬ ∃ p, a.first ≤ p ∧ p < a.first + a.pages ∧
      b.first ≤ p ∧ p < b.first + b.pages := by
  unfold Row.apart
  constructor
  · rintro h ⟨p, hp⟩; omega
  · intro h
    unfold Row.valid at ha hb
    by_cases h' : a.first + a.pages ≤ b.first ∨ b.first + b.pages ≤ a.first
    · exact h'
    · exact False.elim (h ⟨max a.first b.first, by omega⟩)

def eligible (ds : List Row) := ds.flatMap (fun d => (choose d).members)

theorem member {p : Nat} {ds : List Row} :
    p ∈ eligible ds ↔ ∃ d ∈ ds, d.admits p := by
  simp only [eligible, List.mem_flatMap, contains]

theorem distinct {ds : List Row} (h : ds.Pairwise Row.apart) : (eligible ds).Nodup := by
  induction ds with
  | nil => exact List.nodup_nil
  | cons d ds ih =>
    obtain ⟨prior, tail⟩ := List.pairwise_cons.mp h
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range', ih tail, ?_⟩
    rintro p hp q hq rfl
    have hp' := contains.mp hp
    obtain ⟨d', hd', hp''⟩ := member.mp hq
    have a := prior d' hd'
    unfold Row.apart at a
    unfold Row.admits at hp' hp''
    omega

theorem capacity {ds : List Row} (h : ds.Pairwise Row.apart) :
    (eligible ds).length ≤ 1048576 - 256 := by
  have sub : eligible ds ⊆ List.range' 256 (1048576 - 256) := by
    intro p hp
    obtain ⟨d, _, hd⟩ := member.mp hp
    exact (Span.contains (p := p) (s := ⟨256, 1048576 - 256⟩)).mpr ⟨hd.2.2.2.2.1, hd.2.2.2.2.2⟩
  simpa only [List.length_range'] using (distinct h).length_le_of_subset sub

structure Summary where
  least : Nat
  total : Nat

def Summary.push (s : Summary) (d : Row) : Summary :=
  let part := choose d
  if part.pages = 0 then s else
    ⟨if s.least = 0 then part.first else min s.least part.first, s.total + part.pages⟩

def Summary.describes (s : Summary) (ps : List Nat) : Prop :=
  s.total = ps.length ∧ ((s.least = 0 ∧ ps = []) ∨
    (256 ≤ s.least ∧ s.least ∈ ps ∧ ∀ p ∈ ps, s.least ≤ p))

private theorem extend {s : Summary} {ps : List Nat} (h : s.describes ps) (d : Row) :
    (s.push d).describes (ps ++ (choose d).members) := by
  obtain ⟨count, low⟩ := h
  by_cases zero : (choose d).pages = 0
  · simpa [Summary.push, zero, Span.members] using
      (show s.describes ps from ⟨count, low⟩)
  have head : (choose d).first ∈ (choose d).members := Span.contains.mpr (by omega)
  have lo := (contains.mp head).2.2.2.2.1
  simp only [Summary.push, zero, ↓reduceIte, Summary.describes, List.length_append,
    show (choose d).members.length = (choose d).pages by simp [Span.members], count]
  refine ⟨trivial, Or.inr ?_⟩
  rcases low with ⟨hl, rfl⟩ | ⟨old, ho, small⟩
  · simp only [hl, ↓reduceIte, List.nil_append]
    exact ⟨lo, head, fun _ hi => (Span.contains.mp hi).1⟩
  · rw [ite_eq_right (show s.least ≠ 0 by omega)]
    refine ⟨by omega, ?_, ?_⟩
    · by_cases l : s.least ≤ (choose d).first
      · rw [Nat.min_eq_left l]; exact List.mem_append_left _ ho
      · rw [Nat.min_eq_right (by omega)]; exact List.mem_append_right _ head
    · intro p hp
      rcases List.mem_append.mp hp with hx | hx
      · exact Nat.le_trans (Nat.min_le_left _ _) (small p hx)
      · exact Nat.le_trans (Nat.min_le_right _ _) (Span.contains.mp hx).1

private theorem accumulate (ds : List Row) (s : Summary) (ps : List Nat) (h : s.describes ps) :
    (ds.foldl Summary.push s).describes (ps ++ eligible ds) := by
  induction ds generalizing s ps with
  | nil => simpa [eligible] using h
  | cons d ds ih => simpa [eligible] using ih _ _ (extend h d)

def summarize (ds : List Row) := ds.foldl Summary.push ⟨0, 0⟩

theorem summary_exact (ds : List Row) : (summarize ds).describes (eligible ds) :=
  accumulate ds ⟨0, 0⟩ [] ⟨rfl, .inl ⟨rfl, rfl⟩⟩

/-- The observable total is permutation invariant. No order, coverage of
all RAM, or equality of descriptor sizes across machines is assumed. -/
theorem count_eq {a b : List Row} (pa : a.Pairwise Row.apart) (pb : b.Pairwise Row.apart)
    (same : ∀ p, (∃ d ∈ a, d.admits p) ↔ ∃ d ∈ b, d.admits p) :
    (summarize a).total = (summarize b).total := by
  rw [(summary_exact a).1, (summary_exact b).1]
  apply List.Perm.length_eq
  exact (List.perm_ext_iff_of_nodup (distinct pa) (distinct pb)).mpr
    fun p => member.trans ((same p).trans member.symm)

/-- Both output fields fit in 32 bits. The packed result cannot equal
Map.form's malformed-map sentinel. -/
theorem fields {ds : List Row} (h : ds.Pairwise Row.apart) :
    (summarize ds).least < 2^32 ∧ (summarize ds).total ≤ 1048320 ∧
    (summarize ds).total * 2^32 + (summarize ds).least < 2^64 - 1 := by
  obtain ⟨ct, low⟩ := summary_exact ds
  have bound := capacity h
  rcases low with ⟨zero, _⟩ | ⟨_, mem, _⟩
  · omega
  · obtain ⟨_, _, ha⟩ := member.mp mem
    unfold Row.admits at ha
    omega

/-- Once a complete-stride count fits, even the last 8-byte attribute
read (offset 32) lies inside the caller's stable buffer. -/
theorem descriptor_bound {base bytes stride rows i : Nat}
    (endOk : base + bytes < 2^64) (count : rows * stride = bytes)
    (width : 40 ≤ stride) (step : i < rows) :
    base ≤ base + i * stride ∧ base + i * stride + 40 ≤ base + bytes ∧
      base + (i+1)*stride < 2^64 := by
  have b := Nat.mul_le_mul_right stride step
  change (i+1)*stride ≤ rows*stride at b
  rw [Nat.add_mul, Nat.one_mul, count] at b
  rw [Nat.add_mul, Nat.one_mul]
  omega

end FormLang.Experiments.XpsPage
