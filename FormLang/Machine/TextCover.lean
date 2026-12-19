import FormLang.Machine.Sites

namespace FormLang.Machine.TextCover
abbrev Gap := Nat × Nat
abbrev Owner := Sum Proc.Site Gap

def lower : Owner → Nat := Sum.elim Proc.Site.pc Prod.fst
def upper : Owner → Nat := Sum.elim Proc.Site.fall Prod.snd

def tiles (ss : List Proc.Site) (gs : List Gap) : List Owner :=
  List.merge (ss.map Sum.inl) (gs.map Sum.inr) (fun x y => lower x ≤ lower y)

def check (stop p : Nat) : List Owner → Bool
  | [] => p == stop
  | x :: xs => if lower x == p && decide (p < upper x) then check stop (upper x) xs else false

def accept (code : Proc.Code) (ss : List Proc.Site) (gs : List Gap) : Bool :=
  check code.limit code.start (tiles ss gs)

variable {p stop : Nat} {xs : List Owner} {x y : Owner}

private theorem step (h : check stop p (x :: xs) = true) :
    lower x = p ∧ p < upper x ∧ check stop (upper x) xs = true := by
  simp [check, and_assoc] at h
  exact h

private theorem bounds (h : check stop p xs = true) : p ≤ stop ∧
    ∀ z ∈ xs, p ≤ lower z ∧ lower z < upper z ∧ upper z ≤ stop := by
  induction xs generalizing p with
  | nil => simp [check] at h; simp [h]
  | cons t ts ih =>
    obtain ⟨rfl,lt,r⟩ := step h
    obtain ⟨le,b⟩ := ih r
    refine ⟨by omega, fun z m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨Nat.le_refl _,lt,le⟩
    have := b z m
    omega

private theorem apart (h : check stop p xs = true) (mx : x ∈ xs) (my : y ∈ xs) :
    x = y ∨ upper x ≤ lower y ∨ upper y ≤ lower x := by
  induction xs generalizing p with
  | nil => contradiction
  | cons t ts ih =>
    have r := (step h).2.2
    have b := (bounds r).2
    rcases List.mem_cons.mp mx with rfl|hx <;> rcases List.mem_cons.mp my with rfl|hy
    · exact .inl rfl
    · exact .inr (.inl (b _ hy).1)
    · exact .inr (.inr (b _ hx).1)
    exact ih r hx hy

private theorem hit (h : check stop p xs = true) {a} (lo : p ≤ a) (hi : a < stop) :
    ∃ z ∈ xs, lower z ≤ a ∧ a < upper z := by
  induction xs generalizing p with
  | nil => simp [check] at h; omega
  | cons t ts ih =>
    obtain ⟨rfl,_,r⟩ := step h
    by_cases e : a < upper t
    · exact ⟨t,by simp,lo,e⟩
    obtain ⟨z,m,b⟩ := ih r (by omega)
    exact ⟨z,List.mem_cons_of_mem _ m,b⟩

variable {code : Proc.Code} {ss : List Proc.Site} {gs : List Gap}

@[simp] theorem site_mem {s : Proc.Site} : Sum.inl s ∈ tiles ss gs ↔ s ∈ ss := by
  simp [tiles, List.mem_merge]

@[simp] theorem gap_mem {g : Gap} : Sum.inr g ∈ tiles ss gs ↔ g ∈ gs := by
  simp [tiles, List.mem_merge]

def owns (ss : List Proc.Site) (gs : List Gap) (a : Nat) : Owner → Prop
  | .inl s => s ∈ ss ∧ s.pc ≤ a ∧ a < s.fall
  | .inr g => g ∈ gs ∧ g.1 ≤ a ∧ a < g.2

private theorem spec {a} : owns ss gs a x ↔ x ∈ tiles ss gs ∧ lower x ≤ a ∧ a < upper x := by
  cases x <;> simp [owns, lower, upper, Sum.elim]

theorem covered (ok : accept code ss gs = true) {a} (lo : code.start ≤ a) (hi : a < code.limit) :
    ∃ x, owns ss gs a x ∧ ∀ y, owns ss gs a y → y = x := by
  unfold accept at ok
  obtain ⟨z,m,l,u⟩ := hit ok lo hi
  refine ⟨z,spec.mpr ⟨m,l,u⟩,fun w hw => ?_⟩
  obtain ⟨n,d,e⟩ := spec.mp hw
  exact (apart ok n m).resolve_right (by omega)

theorem site_bounds (ok : accept code ss gs = true) {s : Proc.Site} (m : s ∈ ss) :
    code.start ≤ s.pc ∧ s.pc < s.fall ∧ s.fall ≤ code.limit ∧
      ∀ g ∈ gs, s.fall ≤ g.1 ∨ g.2 ≤ s.pc := by
  unfold accept at ok
  have n : Sum.inl s ∈ tiles ss gs := site_mem.mpr m
  obtain ⟨l,u,b⟩ := (bounds ok).2 _ n
  refine ⟨l,u,b,fun g mg => ?_⟩
  exact (apart ok n (gap_mem.mpr mg)).resolve_left (by simp)

end FormLang.Machine.TextCover
