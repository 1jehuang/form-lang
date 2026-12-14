import Std

namespace FormLang.MatrixCircuit

variable {A : Type}
abbrev Wire (A : Type) := (A → UInt8) → UInt16

def Uses (w : Wire A) (a : A) : Prop :=
  ∃ x y, (∀ b, b ≠ a → x b = y b) ∧ w x ≠ w y

def Mono (c : A → A) (w : Wire A) : Prop :=
  ∀ a b, Uses w a → Uses w b → c a = c b

inductive Op where | add | low | neq

def Op.eval : Op → UInt16 → UInt16 → UInt16
  | .add => (· + ·)
  | .low => min
  | .neq => fun a b => if a = b then 0 else 1

def gate (op : Op) (u v : Wire A) : Wire A := fun x => op.eval (u x) (v x)

/-- A free wire is a literal or one zero-extended byte. -/
def Free (w : Wire A) := (∃ k, w = fun _ => k) ∨ (∃ a, w = fun x => (x a).toUInt16)

inductive Built : List (Wire A) → Prop where
  | nil : Built []
  | step {ws} (op : Op) (u v : Wire A) (prev : Built ws)
      (hu : Free u ∨ u ∈ ws) (hv : Free v ∨ v ∈ ws) : Built (gate op u v :: ws)

private theorem free_mono (c : A → A) {w : Wire A} (h : Free w) : Mono c w := by
  rcases h with ⟨k,rfl⟩ | ⟨i,rfl⟩
  · rintro a b ⟨x,y,_,ne⟩; exact (ne rfl).elim
  · rintro a b ⟨x,y,h,ne⟩ ⟨z,t,k,d⟩
    have ai : i = a := Classical.byContradiction fun n => ne (congrArg UInt8.toUInt16 (h i n))
    have bi : i = b := Classical.byContradiction fun n => d (congrArg UInt8.toUInt16 (k i n))
    rw [← ai, ← bi]

private theorem source {op : Op} {u v : Wire A} {a : A} (h : Uses (gate op u v) a) :
    Uses u a ∨ Uses v a := by
  obtain ⟨x,y,h,ne⟩ := h
  by_cases e : u x = u y
  · exact .inr ⟨x,y,h,fun d => ne (by simp [gate,e,d])⟩
  exact .inl ⟨x,y,h,e⟩

/-- An output cannot be made in one gate from separated color classes. -/
def Unsplit (w : Wire A) := ∀ (op : Op) (u v : Wire A) (c : A → A),
    w = gate op u v → Mono c u → Mono c v → Mono c w

variable [DecidableEq A]

private theorem merge {op : Op} {u v : Wire A} {c : A → A}
    (hu : Mono c u) (hv : Mono c v) (bad : ¬Mono c (gate op u v)) :
    ∃ a b, c a ≠ c b ∧ Mono (fun i => if c i = c a then c b else c i) (gate op u v) := by
  obtain ⟨a,ha⟩ : ∃ a, Uses u a := Classical.byContradiction fun h => bad fun i j hi hj =>
    hv i j ((source hi).resolve_left fun d => h ⟨i,d⟩) ((source hj).resolve_left fun d => h ⟨j,d⟩)
  obtain ⟨b,hb⟩ : ∃ b, Uses v b := Classical.byContradiction fun h => bad fun i j hi hj =>
    hu i j ((source hi).resolve_right fun d => h ⟨i,d⟩) ((source hj).resolve_right fun d => h ⟨j,d⟩)
  have two (i) (h : Uses (gate op u v) i) : c i = c a ∨ c i = c b :=
    (source h).imp (hu i a · ha) (hv i b · hb)
  refine ⟨a,b,fun e => bad ?_, ?_⟩ <;> intro i j hi hj <;>
    rcases two i hi with p|p <;> rcases two j hj with q|q <;> grind

private theorem ledger (inputs : List A) (all : ∀ a, a ∈ inputs) (nd : inputs.Nodup)
    {ws : List (Wire A)} (hw : Built ws) (outs : List (Wire A)) (unique : outs.Nodup)
    (present : outs ⊆ ws) (safe : ∀ w ∈ outs, Unsplit w) :
    ∃ (c : A → A) (labels : List A), labels.Nodup ∧ (∀ a, a ∈ labels ↔ ∃ i, c i = a) ∧
      (∀ w ∈ ws, Mono c w) ∧ inputs.length + outs.length ≤ ws.length + labels.length := by
  classical
  induction hw generalizing outs with
  | nil =>
    have : outs = [] := List.eq_nil_iff_forall_not_mem.mpr fun a h => by simpa using present h
    subst outs
    exact ⟨id,inputs,nd,by simp [all],by simp,by simp⟩
  | @step ws op u v prev hu hv ih =>
    let g := gate op u v
    have sub : outs.erase g ⊆ ws := by
      intro w h
      exact (List.mem_cons.mp (present (List.mem_of_mem_erase h))).resolve_left
        (fun e => unique.not_mem_erase (e ▸ h))
    obtain ⟨c,ls,distinct,live,mono,budget⟩ := ih _ (unique.erase g) sub
      (fun w h => safe w (List.mem_of_mem_erase h))
    have mu := hu.elim (free_mono c) (mono u)
    have mv := hv.elim (free_mono c) (mono v)
    by_cases ok : Mono c g
    · refine ⟨c,ls,distinct,live,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨ok,mono⟩
      · have := List.le_length_erase (a := g) (l := outs)
        simp only [List.length_cons]; omega
    have absent : g ∉ outs := fun h => ok (safe g h op u v c rfl mu mv)
    rw [List.erase_of_not_mem absent] at budget
    obtain ⟨a,b,ne,merged⟩ := merge mu mv ok
    have mem : c a ∈ ls := (live _).mpr ⟨a,rfl⟩
    refine ⟨fun i => if c i = c a then c b else c i, ls.erase (c a), distinct.erase _, ?_, ?_, ?_⟩
    · intro z
      rw [List.Nodup.mem_erase_iff distinct, live]
      constructor
      · rintro ⟨diff,i,rfl⟩; exact ⟨i,by simp [diff]⟩
      · rintro ⟨i,rfl⟩; by_cases e : c i = c a <;> simp [e,Ne.symm ne] <;> grind
    · intro w h
      rcases List.mem_cons.mp h with rfl | h
      · exact merged
      intro i j hi hj
      simp only [mono w h i j hi hj]
    · rw [List.length_erase_of_mem mem, List.length_cons]; omega

/-- Any connected family of distinct unsplittable outputs forces one gate per
output in addition to the gates connecting the input components. -/
theorem lower (inputs : List A) (all : ∀ a, a ∈ inputs) (nd : inputs.Nodup)
    {ws : List (Wire A)} (hw : Built ws) (outs : List (Wire A)) (unique : outs.Nodup)
    (present : outs ⊆ ws) (safe : ∀ w ∈ outs, Unsplit w)
    (connected : ∀ c : A → A, (∀ w ∈ ws, Mono c w) → ∀ i j, c i = c j) :
    inputs.length + outs.length ≤ ws.length + 1 := by
  obtain ⟨c,ls,distinct,live,mono,budget⟩ := ledger inputs all nd hw outs unique present safe
  have small : ls.length ≤ 1 := by
    cases ls with
    | nil => simp
    | cons a t =>
      apply distinct.length_le_of_subset (l₂ := [a])
      intro w h
      obtain ⟨i,rfl⟩ := (live w).mp h
      obtain ⟨j,rfl⟩ := (live a).mp (by simp)
      simp [connected c mono i j]
  omega

end FormLang.MatrixCircuit

namespace FormLang.MatrixCircuit

/-- No allowed gate can generate this checkerboard from a row and column,
including addition modulo 65536. -/
theorem checker (op : Op) (p q r s lo hi : UInt16) (big : 1 < hi)
    (step : lo + 1 = hi) (aa : op.eval p r = lo) (ab : op.eval p s = hi)
    (ba : op.eval q r = hi) (bb : op.eval q s = lo) : False := by
  cases op <;> simp only [Op.eval, UInt16.min_def] at * <;> bv_decide

variable {A : Type}

def Changes (x y : A → UInt8) (a : A) := ∀ b, b ≠ a → x b = y b

def Cross (w : Wire A) (a b : A) :=
  ∃ x y z t lo hi, Changes x y a ∧ Changes z t a ∧ Changes x z b ∧ Changes y t b ∧
    1 < hi ∧ lo + 1 = hi ∧ w x = lo ∧ w y = hi ∧ w z = hi ∧ w t = lo

private theorem fixed {u : Wire A} {c : A → A} {a b : A} (h : Mono c u)
    (ha : Uses u a) (diff : c a ≠ c b) {x y : A → UInt8} (d : Changes x y b) : u x = u y :=
  Classical.byContradiction fun n => diff (h a b ha ⟨x,y,d,n⟩)

/-- Every nontrivial coloring of the output support has a crossing witness. -/
theorem unsplit {w : Wire A} (crossing : ∀ c : A → A, ¬Mono c w →
    ∃ a b, c a ≠ c b ∧ Cross w a b) : Unsplit w := by
  intro op u v c eq hu hv
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,b,ne,x,y,z,t,lo,hi,xy,zt,xz,yt,big,step,xx,yy,zz,tt⟩ := crossing c bad
  have diff : lo ≠ hi := by bv_decide
  have ha : Uses w a := ⟨x,y,xy,by rw [xx,yy]; exact diff⟩
  have hb : Uses w b := ⟨x,z,xz,by rw [xx,zz]; exact diff⟩
  subst w
  unfold gate at xx yy zz tt
  rcases source ha with ua|va <;> rcases source hb with ub|vb
  · exact ne (hu a b ua ub)
  · rw [← fixed hv vb ne.symm xy] at yy
    rw [← fixed hu ua ne xz] at zz
    rw [← fixed hu ua ne yt, ← fixed hv vb ne.symm zt] at tt
    exact checker op _ _ _ _ lo hi big step xx zz yy tt
  · rw [← fixed hu ub ne.symm xy] at yy
    rw [← fixed hv va ne xz] at zz
    rw [← fixed hu ub ne.symm zt, ← fixed hv va ne yt] at tt
    exact checker op _ _ _ _ lo hi big step xx yy zz tt
  · exact ne (hv a b va vb)

end FormLang.MatrixCircuit
