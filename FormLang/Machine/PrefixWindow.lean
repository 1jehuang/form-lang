import Std

namespace FormLang.Machine.PrefixWindow

def count (a b d : UInt64) : UInt64 :=
  (if a < b then 0 else a - b) >>> (d &&& 63)

def stride (d : UInt64) : Nat := 2 ^ (d.toNat % 64)

def Window (a b d : UInt64) : Prop :=
  b < a ∧ b.toNat % stride d = 0 ∧ a.toNat % stride d = 0

variable {a b d n c : UInt64}

theorem exactCount (w : Window a b d) (hd : d = 3 ∨ d = 12) :
    (count a b d).toNat = (a.toNat - b.toNat) / stride d := by
  have h := w.1
  unfold count
  rw [ite_eq_right (show ¬a < b from Nat.not_lt_of_ge (Nat.le_of_lt (show b.toNat < a.toNat from h))), UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le a b (Nat.le_of_lt (show b.toNat < a.toNat from h)),
    Nat.shiftRight_eq_div_pow]
  rcases hd with rfl | rfl <;> rfl

theorem positive (w : Window a b d) (hd : d = 3 ∨ d = 12) :
    0 < (count a b d).toNat := by
  rw [exactCount w hd]
  obtain ⟨h, x, y⟩ := w
  change b.toNat < a.toNat at h
  rcases hd with rfl | rfl
  · change b.toNat % 8 = 0 at x
    change a.toNat % 8 = 0 at y
    change 0 < (a.toNat - b.toNat) / 8
    omega
  · change b.toNat % 4096 = 0 at x
    change a.toNat % 4096 = 0 at y
    change 0 < (a.toNat - b.toNat) / 4096
    omega

/-- One ordinary advance or any allowed prefix length. -/
inductive Move (a b d : UInt64) : UInt64 → UInt64 → Prop where
  | single : Move a b d 1 (b + (1 <<< d))
  | run (n : UInt64) (lo : 1 ≤ n) (hi : n ≤ count a b d) : Move a b d n (b + (n <<< d))

theorem advance (w : Window a b d) (hd : d = 3 ∨ d = 12) (m : Move a b d n c) :
    (n <<< d).toNat = n.toNat * stride d ∧ c.toNat = b.toNat + n.toNat * stride d ∧
    b < c ∧ c ≤ a ∧ c.toNat % stride d = 0 := by
  have p := positive w hd
  have e := exactCount w hd
  have bounds : 0 < n.toNat ∧ n.toNat ≤ (a.toNat - b.toNat) / stride d ∧ c = b + (n <<< d) := by
    cases m with
    | single => exact ⟨by decide, e ▸ p, rfl⟩
    | run n l u => exact ⟨l, Nat.le_trans (show n.toNat ≤ (count a b d).toNat from u) (Nat.le_of_eq e), rfl⟩
  obtain ⟨lo, hi, rfl⟩ := bounds
  have s : 0 < stride d := Nat.pow_pos (by decide)
  have le := (Nat.le_div_iff_mul_le s).mp hi
  have lt := Nat.mul_pos lo s
  obtain ⟨h, x, _⟩ := w
  change b.toNat < a.toNat at h
  have top := a.toNat_lt
  have sh : (n <<< d).toNat = n.toNat * stride d := by
    rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    · rfl
    · change n.toNat * stride d < 2^64
      omega
  have add : (b + (n <<< d)).toNat = b.toNat + n.toNat * stride d := by
    rw [UInt64.toNat_add, sh, Nat.mod_eq_of_lt (by omega)]
  refine ⟨sh, add, by exact (show b.toNat < (b + (n <<< d)).toNat by omega), by exact (show (b + (n <<< d)).toNat ≤ a.toNat by omega), ?_⟩
  rw [add, Nat.add_mul_mod_self_right, x]

def spLimit (level fresh : UInt64) : UInt64 :=
  if fresh = 0 then (if level = 4 then 2048 else 4096) else (if level = 2 then 16 else 8)

inductive Walk (level fresh : UInt64) : UInt64 → Prop where
  | start : Walk level fresh 0
  | next {off n c} : Walk level fresh off → off < spLimit level fresh →
      Move (spLimit level fresh) off 3 n c → Walk level fresh c

theorem walkInvariant {l f off} (r : Walk l f off) :
    off ≤ spLimit l f ∧ off.toNat % 8 = 0 ∧ (spLimit l f).toNat % 8 = 0 := by
  induction r with
  | start => unfold spLimit; split <;> split <;> decide
  | next _ h m ih =>
    have k := advance (d := 3) ⟨h, ih.2.1, ih.2.2⟩ (.inl rfl) m
    exact ⟨k.2.2.2.1, k.2.2.2.2, ih.2.2⟩

theorem walkPositive {l f off} (r : Walk l f off) (h : off < spLimit l f) :
    0 < (count (spLimit l f) off 3).toNat :=
  positive ⟨h, (walkInvariant r).2⟩ (.inl rfl)

def pgTop : UInt64 := 0x800000000000

def pgLimit (v len : UInt64) : UInt64 :=
  if v < 0x400000 ∨ v ≥ pgTop ∨ len = 0 then 0 else
  if len > (if pgTop < v then 0 else pgTop - v) then 0 else v + len

def Accepted (v len : UInt64) : Prop :=
  len ≠ 0 ∧ pgLimit v len ≠ 0 ∧ (v ||| len) &&& 4095 = 0

private theorem aligned (x : UInt64) (h : x &&& 4095 = 0) : x.toNat % 4096 = 0 := by
  rw [← show 2^12 = 4096 by decide, ← Nat.and_two_pow_sub_one_eq_mod]
  exact congrArg UInt64.toNat h |> fun e => by rw [UInt64.toNat_and] at e; exact e

private theorem maskZero (x : UInt64) : x &&& 4095 = 0 ↔ x.toNat % 4096 = 0 := by
  refine ⟨aligned x, fun h => UInt64.toNat_inj.mp ?_⟩
  rw [UInt64.toNat_and]
  change x.toNat &&& (2^12 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

private theorem rangeBits {v len} (h : Accepted v len) :
    pgLimit v len = v + len ∧ v < pgLimit v len ∧ pgLimit v len ≤ pgTop ∧
    v &&& 4095 = 0 ∧ pgLimit v len &&& 4095 = 0 := by
  unfold Accepted pgLimit pgTop at *
  obtain ⟨hn, he, hm⟩ := h
  have m := congrArg UInt64.toNat hm
  rw [UInt64.toNat_and, UInt64.toNat_or, Nat.and_or_distrib_right] at m
  change _ ||| _ = (0 : Nat) at m
  obtain ⟨x,y⟩ := Nat.or_eq_zero_iff.mp m
  have a := aligned v (UInt64.toNat_inj.mp (by rw [UInt64.toNat_and]; exact x))
  have b := aligned len (UInt64.toNat_inj.mp (by rw [UInt64.toNat_and]; exact y))
  split at he
  · contradiction
  next h =>
    have hv : v.toNat < 140737488355328 := Nat.lt_of_not_ge (fun z => h (.inr (.inl z)))
    have nt : ¬ (0x800000000000 : UInt64) < v := Nat.not_lt_of_ge (Nat.le_of_lt hv)
    rw [ite_eq_right nt] at he
    split at he
    · exact (he rfl).elim
    next hl =>
      rw [ite_eq_right h, ite_eq_right nt, ite_eq_right hl, maskZero, maskZero]
      have nz : len.toNat ≠ 0 := fun e => hn (UInt64.toNat_inj.mp e)
      change ¬ (0x800000000000 - v : UInt64).toNat < len.toNat at hl
      rw [UInt64.toNat_sub_of_le 0x800000000000 v (Nat.le_of_lt hv)] at hl
      change ¬ 140737488355328 - v.toNat < len.toNat at hl
      change _ = _ ∧ v.toNat < (v + len).toNat ∧ (v + len).toNat ≤ 140737488355328 ∧ _
      rw [UInt64.toNat_add]
      exact ⟨rfl, by omega, by omega, a, by omega⟩

private theorem addExact (v len : UInt64) (h : v < v + len) :
    (v + len).toNat = v.toNat + len.toNat := by
  change v.toNat < (v + len).toNat at h
  rw [UInt64.toNat_add] at h ⊢
  have x := v.toNat_lt
  have y := len.toNat_lt
  apply Nat.mod_eq_of_lt
  by_cases k : v.toNat + len.toNat < 2^64
  · exact k
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem acceptedRange {v len} (h : Accepted v len) :
    (pgLimit v len).toNat = v.toNat + len.toNat ∧ pgLimit v len ≤ pgTop ∧
    Window (pgLimit v len) v 12 := by
  obtain ⟨eq, lt, top, x, y⟩ := rangeBits h
  refine ⟨?_, top, lt, aligned _ x, aligned _ y⟩
  rw [eq] at lt ⊢
  exact addExact v len lt

def boundary (p : UInt64) : UInt64 := (p ||| 0x1fffff) + 1

def endPage (p lim : UInt64) : UInt64 :=
  if boundary p ≤ lim then boundary p else lim

theorem boundaryFacts (p : UInt64) (h : p < pgTop) :
    p < boundary p ∧ boundary p &&& 4095 = 0 ∧ (p ||| 0x1fffff) < boundary p := by
  unfold boundary pgTop at *
  rw [maskZero]
  have lo : p.toNat ≤ (p ||| 0x1fffff).toNat := by rw [UInt64.toNat_or]; exact Nat.left_le_or
  have hi : (p ||| 0x1fffff).toNat ≤ p.toNat + 2097151 := by rw [UInt64.toNat_or]; exact Nat.or_le_add
  have m : (p ||| 0x1fffff).toNat % 4096 ≥ 4095 := by
    rw [UInt64.toNat_or, ← show 2^12 = 4096 by decide, ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_or_distrib_right]
    exact Nat.right_le_or
  change p.toNat < 140737488355328 at h
  change p.toNat < ((p ||| 0x1fffff) + 1).toNat ∧ _ ∧ (p ||| 0x1fffff).toNat < ((p ||| 0x1fffff) + 1).toNat
  rw [UInt64.toNat_add]
  simp only [UInt64.toNat_one]
  omega

private theorem clamp {p lim : UInt64} (w : Window lim p 12) (top : lim ≤ pgTop) :
    Window (endPage p lim) p 12 ∧ endPage p lim ≤ lim := by
  have k := boundaryFacts p (Nat.lt_of_lt_of_le (show p.toNat < lim.toNat from w.1) top)
  unfold endPage
  split
  · exact ⟨⟨k.1, w.2.1, aligned _ k.2.1⟩, by assumption⟩
  · exact ⟨w, Nat.le_refl lim.toNat⟩

/-- Reachability at `check`, forgetting memory tests that can only stop execution. -/
inductive Check (v len : UInt64) : UInt64 → UInt64 → Prop where
  | start : Accepted v len → Check v len v (endPage v (pgLimit v len))
  | within {p e n c} : Check v len p e → Move e p 12 n c → c < e → Check v len c e
  | probe {p e n c} : Check v len p e → Move e p 12 n c → ¬ c < e →
      c < pgLimit v len → Check v len c (endPage c (pgLimit v len))

theorem checkInvariant {v len p e} (r : Check v len p e) :
    Accepted v len ∧ Window e p 12 ∧ e ≤ pgLimit v len := by
  induction r with
  | start h =>
    have k := acceptedRange h
    exact ⟨h, clamp k.2.2 k.2.1⟩
  | within _ m lt ih =>
    have k := advance ih.2.1 (.inr rfl) m
    exact ⟨ih.1, ⟨lt, k.2.2.2.2, ih.2.1.2.2⟩, ih.2.2⟩
  | probe _ m _ lt ih =>
    have k := advance ih.2.1 (.inr rfl) m
    have h := acceptedRange ih.1
    exact ⟨ih.1, clamp ⟨lt, k.2.2.2.2, h.2.2.2.2⟩ h.2.1⟩

theorem discardPositive {v len p e} (r : Check v len p e) :
    0 < (count e p 12).toNat := positive (checkInvariant r).2.1 (.inr rfl)

end FormLang.Machine.PrefixWindow
