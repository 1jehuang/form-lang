import FormLang.Sys.KBootPages
import FormLang.X86Ni

/-! Live boot table words retain their image meaning across hardware A/D writes.
Unlike `X86.ADonly`, the relation below fixes *every* non-A/D bit. The address
`frame * 4096 + index` follows X86's word-addressed page-table abstraction. -/
namespace FormLang.Architecture.BootCacheLive
open X86 X86.Ni Sys.KBootPages

/-- Pointwise equality except accessed/dirty bits, with no restriction on roots. -/
def SameMem (m n : Nat → Nat) : Prop := ∀ a, Same (m a) (n a)

theorem SameMem.refl (m : Nat → Nat) : SameMem m m := fun _ => Same.refl _

theorem SameMem.trans {m n p : Nat → Nat} (h : SameMem m n) (g : SameMem n p) :
    SameMem m p := fun a => (h a).trans (g a)

theorem sameMem_upd (m : Nat → Nat) (a v : Nat) (h : Same v (m a)) :
    SameMem (upd m a v) m := by
  intro x
  by_cases hx : x = a
  · subst x; simpa [upd] using h
  · simpa [upd, hx] using Same.refl (m x)

/-- Strong preservation, including faults, large pages, and arbitrary walk starts. -/
theorem walkL_same (va : Nat) : ∀ l b w u x m,
    SameMem (walkL va l b w u x m).2.2 m
  | 0, b, w, u, x, m => by
    rw [walkL]; split
    · exact sameMem_upd _ _ _ (same_setA _)
    · exact SameMem.refl _
  | l + 1, b, w, u, x, m => by
    rw [walkL]; split
    · simp only; split
      · exact sameMem_upd _ _ _ (same_setA _)
      · exact (walkL_same va l _ _ _ _ _).trans
          (sameMem_upd _ _ _ (same_setA _))
    · exact SameMem.refl _

theorem xmiss_same (s : MSt) (va : Nat) (wr : Bool) :
    SameMem (xmiss s va wr).2.2.2 s.mem := by
  have hw : SameMem (walkFrom s va).2.2 s.mem := walkL_same va _ _ _ _ _ _
  unfold xmiss
  generalize walkFrom s va = r at *
  rcases r with ⟨_ | L, c, m⟩
  · exact hw
  · dsimp only; split
    · cases wr
      · exact hw
      · exact (sameMem_upd _ _ _ (same_setD _)).trans hw
    · exact hw

theorem xlate_same (s : MSt) (va : Nat) (wr : Bool) :
    SameMem (xlate s va wr).2.2.2 s.mem := by
  unfold xlate
  split
  · exact SameMem.refl _
  · split
    · exact SameMem.refl _
    · exact xmiss_same s va wr

/-- Every table word of both checked tenants agrees with its actual image word,
not merely the expected layout. Data bytes outside these slots stay unconstrained. -/
def Tables (b : ByteArray) (m : Nat → Nat) : Prop :=
  ∀ t l, l < 4 → ∀ i, i < 512 →
    Same (m ((Sys.KBootPages.root t + l) * 4096 + i))
      (entry b (Sys.KBootPages.root t + l) i)

/-- Image certificate, table realization and the active tenant root are separate
obligations. In particular a certificate is not a claim about initial caches. -/
structure Live (b : ByteArray) (t : Tenant) (s : MSt) : Prop where
  certified : accept b = true
  tables : Tables b s.mem
  activeRoot : X86.root s = Sys.KBootPages.root t * 4096

theorem tables_preserved {b : ByteArray} {m n : Nat → Nat}
    (tables : Tables b m) (h : SameMem n m) : Tables b n := by
  intro t l hl i hi
  exact (h _).trans (tables t l hl i hi)

theorem live_of_job {b : ByteArray} {t : Tenant} {s : MSt}
    (cert : accept b = true) (tables : Tables b s.mem)
    (cr3 : s.cr3 = jobCR3 b t) : Live b t s := by
  refine ⟨cert, tables, ?_⟩
  have ht : t ∈ [Tenant.a, .b] := by cases t <;> simp
  have h := cert
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  simp [X86.root, cr3, h.2 t ht]

/-- A checked image pins the semantic bits of every live table entry. -/
theorem live_expected {b : ByteArray} {t : Tenant} {s : MSt} (h : Live b t s)
    (tenant : Tenant) (l i : Nat) (hl : l < 4) (hi : i < 512) :
    Same (s.mem ((Sys.KBootPages.root tenant + l) * 4096 + i))
      (expected tenant l i) := by
  have cert := h.certified
  simp only [accept, Bool.and_eq_true] at cert
  have cert : check b = true := cert.1
  rw [← checked cert tenant l hl i hi]
  exact h.tables tenant l hl i hi

/-- The translation result state, before any explicit data store. -/
def translated (s : MSt) (va : Nat) (wr : Bool) : MSt :=
  { s with mem := (xlate s va wr).2.2.2, tlb := (xlate s va wr).2.1 }

theorem live_translate {b : ByteArray} {t : Tenant} {s : MSt}
    (h : Live b t s) (va : Nat) (wr : Bool) : Live b t (translated s va wr) := by
  exact ⟨h.certified, tables_preserved h.tables (xlate_same s va wr), h.activeRoot⟩

/-- Prefix decoding is completely insensitive to hardware A/D changes. -/
theorem pre_same {m n : Nat → Nat} (h : SameMem m n) (va k : Nat) :
    ∀ l b w u x, pre m va k l b w u x = pre n va k l b w u x
  | 0, b, w, u, x => by simp [pre]
  | l + 1, b, w, u, x => by
    rw [pre, pre]
    split
    · rfl
    · simp only [same_present (h _), same_ps (h _), same_nb (h _),
        same_w (h _), same_u (h _), same_xd (h _)]
      split
      · exact pre_same h va k l _ _ _ _
      · rfl

/-- Semantic cache condition: every active PSC entry equals the root prefix for
all addresses in its key region. This does not assume the cache was initially empty. -/
def PscSound (s : MSt) : Prop :=
  ∀ va k p, k ≤ 2 → s.psc (pcid s) k (pkey va k) = some p →
    pre s.mem va k 3 (X86.root s) true true false = some p

theorem pscSound_same {s r : MSt} (h : PscSound s) (mem : SameMem r.mem s.mem)
    (cr3 : r.cr3 = s.cr3) (cache : r.psc = s.psc) : PscSound r := by
  intro va k p hk hp
  have eqroot : X86.root r = X86.root s := by simp [X86.root, cr3]
  have eqpcid : pcid r = pcid s := by simp [pcid, cr3]
  rw [cache, eqpcid] at hp
  rw [pre_same mem, eqroot]
  exact h va k p hk hp

theorem pscSound_translate {s : MSt} (h : PscSound s) (va : Nat) (wr : Bool) :
    PscSound (translated s va wr) :=
  pscSound_same h (xlate_same s va wr) rfl rfl

/-- PSC key equality fixes every index read strictly above the cached level. -/
theorem idx_of_key {va vb k j : Nat} (h : pkey va k = pkey vb k) (hj : k < j) :
    idx va j = idx vb j := by
  have e : 12 + 9 * j = (21 + 9 * k) + 9 * (j - k - 1) := by omega
  unfold pkey at h
  unfold idx
  rw [e, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- A root prefix depends on the PSC key, not on offsets inside its region. -/
theorem pre_key {va vb k : Nat} (h : pkey va k = pkey vb k) (m : Nat → Nat) :
    ∀ l b w u x, k ≤ l → pre m va k l b w u x = pre m vb k l b w u x
  | 0, b, w, u, x, hk => by
    have hk0 : k = 0 := by omega
    subst k
    simp [pre]
  | l + 1, b, w, u, x, hk => by
    rw [pre, pre]
    split
    · rfl
    · next hn =>
      have hj : k < l + 1 := by omega
      rw [idx_of_key h hj]
      dsimp only
      split
      · exact pre_key h m l _ _ _ _ (by omega)
      · rfl

/-- Filling PSC slots from the root establishes a sound prefix for the whole key
region. Existing unrelated entries must already be sound. -/
theorem pscSound_fill {s : MSt} (h : PscSound s) (va : Nat) :
    PscSound { s with psc := fillPsc s va } := by
  intro vb k p hk hp
  change fillPsc s va (pcid s) k (pkey vb k) = some p at hp
  change pre s.mem vb k 3 (X86.root s) true true false = some p
  unfold fillPsc at hp
  split at hp
  · exact h vb k p hk hp
  · dsimp only at hp
    split at hp
    · next hc =>
      split at hp
      · next z hz =>
        have heq : z = p := Option.some.inj hp
        subst z
        rw [pre_key hc.2.2 s.mem 3 _ _ _ _ (by omega)]
        exact hz
      · exact h vb k p hk hp
    · exact h vb k p hk hp

/-- The PSC fill used by an actual load remains sound in the A/D-updated memory. -/
theorem pscSound_translate_fill {s : MSt} (h : PscSound s) (va : Nat) (wr : Bool) :
    PscSound { translated s va wr with psc := fillPsc s va } :=
  pscSound_same (pscSound_fill h va) (xlate_same s va wr) rfl rfl

/-- Actual load execution preserves the live image relation, including faults. -/
theorem live_load {b : ByteArray} {t : Tenant} {s : MSt} (h : Live b t s) (rd ra : Nat) :
    Live b t (step (.ld rd ra) s).1 := by
  have ht := live_translate h (s.reg ra) false
  unfold translated at ht
  simp only [step]
  generalize xlate s (s.reg ra) false = r at ht ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩ <;>
    exact ⟨ht.certified, ht.tables, ht.activeRoot⟩

/-- Actual load execution preserves PSC soundness, including the new fills. -/
theorem pscSound_load {s : MSt} (h : PscSound s) (rd ra : Nat) :
    PscSound (step (.ld rd ra) s).1 := by
  have ht := pscSound_translate_fill h (s.reg ra) false
  unfold translated at ht
  simp only [step]
  generalize xlate s (s.reg ra) false = r at ht ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩ <;> exact ht

/-- Loader projection into the model's table-word addressing convention. This is
not a theorem about the real ELF loader's byte writes. -/
def imageMem (b : ByteArray) (a : Nat) : Nat := entry b (a / 4096) (a % 4096)

theorem imageMem_tables (b : ByteArray) : Tables b (imageMem b) := by
  intro t l hl i hi
  have hi' : i < 4096 := by omega
  simp [imageMem, Nat.add_div, Nat.add_mod, Nat.mod_eq_of_lt hi',
    Nat.div_eq_of_lt hi', Nat.not_le.mpr hi', Same.refl]

/-- Empty caches are an explicit initialization policy, not a certificate fact. -/
def initial (b : ByteArray) (t : Tenant) : MSt where
  reg := fun _ => 0
  mem := imageMem b
  cr3 := jobCR3 b t
  cpl := 3
  tlb := fun _ _ => none
  btb := fun _ => none
  specCtrl := 0

theorem initial_live {b : ByteArray} (cert : accept b = true) (t : Tenant) :
    Live b t (initial b t) := live_of_job cert (imageMem_tables b) rfl

theorem pscSound_cold {s : MSt}
    (cold : ∀ k key, s.psc (pcid s) k key = none) : PscSound s := by
  intro va k p _ hp
  rw [cold] at hp
  contradiction

theorem initial_psc (b : ByteArray) (t : Tenant) : PscSound (initial b t) :=
  pscSound_cold (fun _ _ => rfl)

/-- Arbitrary register-selected loads, with each cache fill carried forward. -/
def loads : List (Nat × Nat) → MSt → MSt
  | [], s => s
  | (rd, ra) :: rest, s => loads rest (step (.ld rd ra) s).1

theorem loads_preserve {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (ops : List (Nat × Nat)) :
    Live b t (loads ops s) ∧ PscSound (loads ops s) := by
  induction ops generalizing s with
  | nil => exact ⟨live, psc⟩
  | cons op rest ih => exact ih (live_load live op.1 op.2) (pscSound_load psc op.1 op.2)

end FormLang.Architecture.BootCacheLive
