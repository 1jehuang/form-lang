import FormLang.Experiments.MyersUnary

/-! All-pairs edit distance with opaque inputs. No restriction on computation
between rounds or choice of later queries. A round reveals at most `k` exact
pair distances. The inputs themselves are not readable in this model. -/
namespace FormLang.MyersOracle
open MyersUnary

abbrev Edge := Nat × Nat
abbrev Input := Nat → List UInt8
abbrev Table := Edge → Nat

def valid (n : Nat) (e : Edge) := e.1 < e.2 ∧ e.2 < n
def score (x : Input) (e : Edge) := distance (x e.1) (x e.2)
def shape (len : Nat → Nat) (n : Nat) (x : Input) := ∀ i < n, (x i).length = len i

inductive Strategy (n k : Nat) where
  | answer (a : Table)
  | ask (es : List Edge) (capacity : es.length ≤ k) (legal : ∀ e ∈ es, valid n e)
      (next : List Nat → Strategy n k)

variable {n k : Nat}

def Strategy.run (x : Input) : Strategy n k → Table × List Edge × Nat
  | .answer a => (a, [], 0)
  | .ask es _ _ next =>
    let r := (next (es.map (score x))).run x
    (r.1, es ++ r.2.1, r.2.2 + 1)

def Correct (len : Nat → Nat) (s : Strategy n k) :=
  ∀ x, shape len n x → ∀ e, valid n e → (s.run x).1 e = score x e

private theorem transcript (s : Strategy n k) (x y : Input)
    (h : ∀ e ∈ (s.run x).2.1, score x e = score y e) : s.run x = s.run y := by
  induction s with
  | answer => rfl
  | ask es cap legal next ih =>
    simp only [Strategy.run, List.mem_append] at h ⊢
    have same : es.map (score x) = es.map (score y) :=
      List.map_congr_left (fun e he => h e (.inl he))
    rw [← same, ih _ (fun e he => h e (.inr he))]

private theorem budget (s : Strategy n k) (x : Input) :
    (s.run x).2.1.length ≤ k * (s.run x).2.2 ∧ ∀ e ∈ (s.run x).2.1, valid n e := by
  induction s with
  | answer => simp [Strategy.run]
  | ask es cap legal next ih =>
    obtain ⟨bound, ok⟩ := ih (es.map (score x))
    simp only [Strategy.run, List.length_append, Nat.mul_succ, List.mem_append]
    exact ⟨by omega, fun e he => he.elim (legal e) (ok e)⟩

/-- The base instance has a different symbol for each word. -/
def hard (len : Nat → Nat) (i : Nat) := List.replicate (len i) i.toUInt8

private theorem symbols (i j : Nat) (hi : i < 256) (hj : j < 256) (hne : i ≠ j) :
    i.toUInt8 ≠ j.toUInt8 := by
  intro h
  have ht := congrArg UInt8.toNat h
  change i % 256 = j % 256 at ht
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at ht
  exact hne ht

private theorem different (m l : Nat) {a b : UInt8} (h : a ≠ b) :
    distance (List.replicate m a) (List.replicate l b) = max m l := by
  simp [unary, List.count_replicate, Ne.symm h]

/-- Change one word's symbol, preserving its length. The two complete
    distance matrices then disagree on precisely the selected edge. -/
theorem isolate (len : Nat → Nat) (pos : ∀ i < n, 0 < len i) (small : n ≤ 256)
    (e : Edge) (he : valid n e) : ∃ y, shape len n y ∧
      score (hard len) e ≠ score y e ∧
      ∀ f, valid n f → f ≠ e → score (hard len) f = score y f := by
  obtain ⟨i,j⟩ := e
  change i < j ∧ j < n at he
  let rename := fun a : Nat => if a = i then j else a
  let y := fun a => List.replicate (len a) (rename a).toUInt8
  refine ⟨y, fun a _ => List.length_replicate, ?_, ?_⟩
  · change distance (hard len i) (hard len j) ≠ distance (y i) (y j)
    rw [hard, hard, different _ _ (symbols i j (by omega) (by omega) (by omega))]
    have pi := pos i (by omega)
    have pj := pos j he.2
    simp [y, rename, show j ≠ i by omega, unary]
    omega
  · rintro ⟨a,b⟩ hab ne
    change a < b ∧ b < n at hab
    have distinct : rename a ≠ rename b := by
      simp only [rename]
      simp only [ne_eq, Prod.mk.injEq] at ne
      split <;> split <;> omega
    have bound : ∀ u < n, rename u < 256 := by
      intro u hu
      unfold rename
      split <;> omega
    change distance (hard len a) (hard len b) = distance (y a) (y b)
    rw [hard, hard, different _ _ (symbols a b (by omega) (by omega) (by omega))]
    exact (different _ _ (symbols _ _ (bound a (by omega)) (bound b hab.2) distinct)).symm

/-- Adaptivity cannot recover an omitted pair from all other answers. -/
theorem necessary (len : Nat → Nat) (pos : ∀ i < n, 0 < len i) (small : n ≤ 256)
    (s : Strategy n k) (ok : Correct len s) (e : Edge) (he : valid n e) :
    e ∈ (s.run (hard len)).2.1 := by
  apply Decidable.byContradiction
  intro missed
  obtain ⟨y, hy, diff, rest⟩ := isolate len pos small e he
  have same := transcript s (hard len) y fun f hf =>
    rest f ((budget s (hard len)).2 f hf) (by rintro rfl; contradiction)
  have hx : shape len n (hard len) := fun _ _ => List.length_replicate
  exact diff ((ok _ hx e he).symm.trans ((congrArg (fun r => r.1 e) same).trans (ok y hy e he)))

/-- List the upper triangle by adjoining the new vertex's incident edges. -/
def triangle : Nat → List Edge
  | 0 => []
  | m+1 => triangle m ++ (List.range m).map (fun i => (i,m))

theorem mem_triangle (m : Nat) (e : Edge) : e ∈ triangle m ↔ valid m e := by
  obtain ⟨i,j⟩ := e
  induction m with
  | zero => simp [triangle, valid]
  | succ m ih =>
    rw [triangle, List.mem_append, ih]
    simp only [valid, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨a,ha,eq⟩) <;> omega
    · intro h
      by_cases hj : j = m
      · exact Or.inr ⟨i, by omega, rfl, hj.symm⟩
      · exact Or.inl (by omega)

theorem distinct_edges (m : Nat) : (triangle m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [triangle, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · simp only [List.Nodup, List.pairwise_map, ne_eq, Prod.mk.injEq, and_true]
      exact List.nodup_range
    · intro e he f other eq
      subst f
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp other
      exact (Nat.lt_irrefl m) ((mem_triangle _ _).mp he).2

theorem twice_size (m : Nat) : 2 * (triangle m).length = m * (m-1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [triangle, List.length_append, List.length_map, List.length_range, Nat.mul_add, ih]
    cases m with
    | zero => rfl
    | succ m => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]; omega

/-- No assumption of explicit coverage: it follows from correctness alone. -/
theorem lower (len : Nat → Nat) (pos : ∀ i < n, 0 < len i) (small : n ≤ 256)
    (s : Strategy n k) (ok : Correct len s) :
    n * (n-1) ≤ 2 * (k * (s.run (hard len)).2.2) := by
  rw [← twice_size]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (budget s _).1
  exact (distinct_edges n).length_le_of_subset fun e he =>
    necessary len pos small s ok e ((mem_triangle _ _).mp he)

/-- For 2k+1 words, one round per text j. Query the k cyclic predecessors
    of j. Store each pair in increasing order for the oracle interface. -/
def edge (k j d : Nat) : Edge :=
  if d ≤ j then (j-d,j) else (j,2*k+1+j-d)

def batch (k j : Nat) := (List.range k).map fun t => edge k j (t+1)

private theorem legal_batch (j : Nat) (hj : j < 2*k+1) :
    ∀ e ∈ batch k j, valid (2*k+1) e := by
  intro e h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp ht
  unfold edge
  split <;> simp only [valid] <;> omega

/-- A short gap is covered directly and a long gap by wrapping around. -/
theorem cyclic_cover (e : Edge) (he : valid (2*k+1) e) :
    ∃ j ∈ List.range (2*k+1), e ∈ batch k j := by
  obtain ⟨i,j⟩ := e
  change i < j ∧ j < 2*k+1 at he
  by_cases gap : j-i ≤ k
  · refine ⟨j, List.mem_range.mpr he.2, List.mem_map.mpr ⟨j-i-1, List.mem_range.mpr (by omega), ?_⟩⟩
    unfold edge
    split <;> simp only [Prod.mk.injEq, and_true] <;> omega
  · refine ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨2*k+i-j, List.mem_range.mpr (by omega), ?_⟩⟩
    unfold edge
    split <;> simp only [Prod.mk.injEq, true_and] <;> omega

private def remember (a : Table) (es : List Edge) (vs : List Nat) : Table :=
  fun e => if e ∈ es then vs[es.idxOf e]?.getD 0 else a e

private theorem stored (a : Table) (es : List Edge) (x : Input) (e : Edge) :
    remember a es (es.map (score x)) e = if e ∈ es then score x e else a e := by
  unfold remember
  split
  · rename_i h
    rw [List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h),
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)]
    rfl
  · rfl

private def play (k : Nat) (js : List Nat) (h : ∀ j ∈ js, j < 2*k+1)
    (saved : Table) : Strategy (2*k+1) k :=
  match js with
  | [] => .answer saved
  | j :: rest => .ask (batch k j) (by simp [batch]) (legal_batch j (h j (by simp)))
      fun vs => play k rest (fun u hu => h u (List.mem_cons_of_mem j hu))
        (remember saved (batch k j) vs)

private theorem play_spec (js : List Nat) (h : ∀ j ∈ js, j < 2*k+1)
    (saved : Table) (x : Input) :
    ((play k js h saved).run x).2.2 = js.length ∧
    ∀ e, saved e = score x e ∨ (∃ j ∈ js, e ∈ batch k j) →
      ((play k js h saved).run x).1 e = score x e := by
  induction js generalizing saved with
  | nil => simp [play, Strategy.run]
  | cons j rest ih =>
    simp only [play, Strategy.run, List.length_cons]
    refine ⟨congrArg Nat.succ (ih _ _).1, ?_⟩
    intro e he
    apply (ih _ _).2
    rw [stored]
    split
    · exact .inl rfl
    · rename_i missed
      rcases he with old | ⟨u,hu,hit⟩
      · exact .inl old
      rcases List.mem_cons.mp hu with rfl | mem
      · contradiction
      · exact .inr ⟨u,mem,hit⟩

def cyclic (k : Nat) := play k (List.range (2*k+1)) (fun _ h => List.mem_range.mp h) (fun _ => 0)

theorem optimal (hk : 0 < k) (small : 2*k+1 ≤ 256) (len : Nat → Nat)
    (pos : ∀ i < 2*k+1, 0 < len i) :
    Correct len (cyclic k) ∧ (∀ x, ((cyclic k).run x).2.2 = 2*k+1) ∧
    ∀ s : Strategy (2*k+1) k, Correct len s → 2*k+1 ≤ (s.run (hard len)).2.2 := by
  have spec := fun x => play_spec (k := k) (List.range (2*k+1))
    (fun _ h => List.mem_range.mp h) (fun _ => 0) x
  refine ⟨fun x _ e he => (spec x).2 e (.inr (cyclic_cover e he)),
    fun x => (spec x).1.trans List.length_range, ?_⟩
  intro s ok
  have h := lower len pos small s ok
  rw [Nat.add_sub_cancel, Nat.mul_comm (2*k+1), Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h (by decide)) hk

/-! Stronger promise: the input consists of pairwise distinct, nonconstant
    words of equal length. The base and adversary both satisfy this promise. -/

/-- Equal-length strings cannot be transformed with one insertion or deletion.
    Thus a shared leading byte preserves any known distance at most two. -/
private theorem prefix_small (p x y : List UInt8) (len : x.length = y.length)
    (small : distance x y ≤ 2) : distance (p ++ x) (p ++ y) = distance x y := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have a := length_lb (p ++ x) (c :: (p ++ y))
    have b := length_lb (p ++ y) (c :: (p ++ x))
    rw [symmetric (p ++ y)] at b
    simp only [List.length_cons, List.length_append] at a b
    rw [List.cons_append, List.cons_append, distance, ih, ite_eq_left rfl]
    omega

private theorem two (a b c d : UInt8) (h : b ≠ d) :
    distance [a,b] [c,d] = if a = c then 1 else 2 := by
  have ha := length_lb [b] [c,d]
  have hb := length_lb [d] [a,b]
  rw [symmetric [d]] at hb
  simp only [List.length_cons, List.length_nil] at ha hb
  have one : distance [b] [d] = 1 := by simp [distance, h]
  rw [distance, one]
  split <;> omega

/-- There is a byte differing from the head, and no two words are equal. -/
def Diverse (n : Nat) (x : Input) : Prop :=
  (∀ i < n, ∃ c ∈ x i, some c ≠ (x i).head?) ∧
  (∀ e, valid n e → x e.1 ≠ x e.2)

/-- Last byte identifies the word. Penultimate bytes encode a partition. -/
def coded (p : Nat) (color : Nat → Nat) (i : Nat) : List UInt8 :=
  List.replicate (p+1) 255 ++ [(color i).toUInt8, i.toUInt8]

private theorem diverse (p : Nat) (color : Nat → Nat) (small : n ≤ 255) :
    Diverse n (coded p color) := by
  constructor
  · intro i hi
    refine ⟨i.toUInt8, by simp [coded], ?_⟩
    have ne := symbols i 255 (by omega) (by decide) (by omega)
    change i.toUInt8 ≠ 255 at ne
    simp [coded, List.replicate_succ, ne]
  · rintro ⟨i,j⟩ he eq
    change i < j ∧ j < n at he
    have ne := symbols i j (by omega) (by omega) (by omega)
    simp [coded, ne] at eq

private theorem coded_score (p : Nat) (color : Nat → Nat) (small : n ≤ 255)
    (e : Edge) (he : valid n e) : score (coded p color) e =
      if (color e.1).toUInt8 = (color e.2).toUInt8 then 1 else 2 := by
  obtain ⟨i,j⟩ := e
  change i < j ∧ j < n at he
  have pair := two (color i).toUInt8 i.toUInt8 (color j).toUInt8 j.toUInt8
    (symbols i j (by omega) (by omega) (by omega))
  simp only [score, coded]
  rw [prefix_small _ [(color i).toUInt8, i.toUInt8] [(color j).toUInt8, j.toUInt8] rfl (by rw [pair]; split <;> omega), pair]

def OnDiverse (p : Nat) (s : Strategy n k) :=
  ∀ x, shape (fun _ => p+3) n x → Diverse n x →
    ∀ e, valid n e → (s.run x).1 e = score x e

/-- Every pair matters even when all the correct answers are 2. On a missed
    edge only, changing one byte makes the answer 1 without creating a duplicate. -/
theorem diverse_lower (p : Nat) (small : n ≤ 255) (s : Strategy n k)
    (ok : OnDiverse p s) : n * (n-1) ≤ 2 * (k * (s.run (coded p id)).2.2) := by
  have ans (color : Nat → Nat) (e : Edge) (he : valid n e) :=
    ok (coded p color) (fun i _ => by simp [coded]) (diverse p color small) e he
  have base (e : Edge) (he : valid n e) : score (coded p id) e = 2 := by
    rw [coded_score p id small e he]
    unfold valid at he
    exact ite_eq_right (symbols e.1 e.2 (by omega) (by omega) (by omega))
  rw [← twice_size]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (budget s _).1
  apply (distinct_edges n).length_le_of_subset
  rintro ⟨i,j⟩ hij
  have he := (mem_triangle _ _).mp hij
  have limits : i < j ∧ j < n := he
  let color := fun a : Nat => if a = i then j else a
  apply Decidable.byContradiction
  intro missed
  have same : s.run (coded p id) = s.run (coded p color) := by
    apply transcript
    rintro ⟨a,b⟩ hab
    have hv := (budget s (coded p id)).2 (a,b) hab
    have bounds : a < b ∧ b < n := hv
    have ne : a ≠ i ∨ b ≠ j := by
      by_cases h : a = i
      · exact .inr (by rintro rfl; subst a; contradiction)
      · exact .inl h
    have diff : color a ≠ color b := by unfold color; split <;> split <;> omega
    have bound : ∀ u < n, color u < 256 := by intro u hu; unfold color; split <;> omega
    rw [base _ hv, coded_score p color small _ hv]
    exact (ite_eq_right (symbols _ _ (bound a (by omega)) (bound b bounds.2) diff)).symm
  have h := ans id (i,j) he
  rw [same, ans color _ he, base _ he, coded_score p color small _ he] at h
  simp [color] at h

/-- With four pair answers per round and nine nonconstant distinct words of
    any common length ≥3, the cyclic schedule has exact minimax cost nine. -/
theorem nine (p : Nat) :
    OnDiverse p (cyclic 4) ∧ (∀ x, ((cyclic 4).run x).2.2 = 9) ∧
    ∀ s : Strategy 9 4, OnDiverse p s → 9 ≤ (s.run (coded p id)).2.2 := by
  obtain ⟨correct, rounds, _⟩ := optimal (k := 4) (by decide) (by decide)
    (fun _ => p+3) (by intro i _; omega)
  refine ⟨fun x hx _ => correct x hx, rounds, ?_⟩
  intro s ok
  have h := diverse_lower p (by decide) s ok
  omega

/-- Slot s = rotation + stream in packed9. The physical lane l has
    pattern (s+l)%9 and its text is (s+4)%9. -/
def windowEdge (s l : Nat) : Edge :=
  let i := (s+l)%9
  let j := (s+4)%9
  (min i j, max i j)

/-- The implementation reverses the order of the four predecessor lanes. -/
theorem lane_correspondence (s l : Nat) (hl : l < 4) :
    windowEdge s l = edge 4 ((s+4)%9) (4-l) := by
  simp only [windowEdge, edge]
  split <;> simp only [Prod.mk.injEq] <;> omega

/-- Invert the rotation analytically. Every required edge is assigned to
    a particular group, stream, and lane, without enumerating pairs. -/
theorem window_cover (e : Edge) (he : valid 9 e) :
    ∃ g < 3, ∃ t < 3, ∃ l < 4, windowEdge (3*g+t) l = e := by
  obtain ⟨j,hj,member⟩ := cyclic_cover (k := 4) e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp member
  have hj' : j < 9 := List.mem_range.mp hj
  have hu' : u < 4 := List.mem_range.mp hu
  let s := (j+5)%9
  have hs : s < 9 := by unfold s; omega
  have restore : (s+4)%9 = j := by unfold s; omega
  refine ⟨s/3, by omega, s%3, by omega, 3-u, by omega, ?_⟩
  rw [show 3*(s/3)+s%3 = s by omega, lane_correspondence s (3-u) (by omega),
      restore, show 4-(3-u) = u+1 by omega]

end FormLang.MyersOracle
