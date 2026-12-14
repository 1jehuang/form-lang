import Std

namespace FormLang.Utf8

def Cont (b : UInt8) : Prop := 128 ≤ b.toNat ∧ b.toNat < 192

def Three (a b : UInt8) : Prop :=
      ((UInt8.toNat a = 224 ∧ 160 ≤ UInt8.toNat b ∧ b.toNat < 192) ∨
       ((225 ≤ a.toNat ∧ a.toNat ≤ 236 ∨ 238 ≤ a.toNat ∧ a.toNat ≤ 239) ∧ Cont b) ∨
       (a.toNat = 237 ∧ 128 ≤ b.toNat ∧ b.toNat < 160))

def Four (a b : UInt8) : Prop :=
      ((UInt8.toNat a = 240 ∧ 144 ≤ UInt8.toNat b ∧ b.toNat < 192) ∨
       (241 ≤ a.toNat ∧ a.toNat ≤ 243 ∧ Cont b) ∨
       (a.toNat = 244 ∧ 128 ≤ b.toNat ∧ b.toNat < 144))

/-- RFC 3629 byte grammar, one scalar per constructor. -/
inductive Valid : List UInt8 → Prop where
  | nil : Valid []
  | ascii {a xs} : UInt8.toNat a < 128 → Valid xs → Valid (a :: xs)
  | two {a b xs} : 194 ≤ UInt8.toNat a ∧ a.toNat < 224 → Cont b → Valid xs → Valid (a :: b :: xs)
  | three {a b c xs} : Three a b →
      Cont c → Valid xs → Valid (a :: b :: c :: xs)
  | four {a b c d xs} : Four a b →
      Cont c → Cont d → Valid xs → Valid (a :: b :: c :: d :: xs)

def Second (p x : Nat) : Prop :=
  (p = 224 → 160 ≤ x) ∧ (p = 237 → x < 160) ∧
  (p = 240 → 144 ≤ x) ∧ (p = 244 → x < 144)

def Need (p q r : Nat) : Prop := 192 ≤ p ∨ 224 ≤ q ∨ 240 ≤ r

/-- Most recent byte first. EOF is a non-continuation. -/
def Scan (p q r : Nat) : List UInt8 → Prop
  | [] => ¬ Need p q r
  | x :: xs => (x.toNat < 192 ∨ 194 ≤ x.toNat ∧ x.toNat ≤ 244) ∧
      (Cont x ↔ Need p q r) ∧ Second p x.toNat ∧ Scan x.toNat p q xs

def Local := Scan 0 0 0

private theorem clean {p q r : Nat} (h : ¬ Need p q r) (xs : List UInt8) :
    Scan p q r xs ↔ Local xs := by
  have hp : p < 192 := by unfold Need at h; omega
  have hq : q < 224 := by unfold Need at h; omega
  have shift (x : Nat) : Need x p q ↔ Need x 0 0 := by unfold Need; omega
  have shift' (x y : Nat) : Need y x p ↔ Need y x 0 := by unfold Need; omega
  have hs (x : Nat) : Second p x := by unfold Second; omega
  have hz (x : Nat) : Second 0 x := by unfold Second; omega
  have hn : ¬ Need 0 0 0 := by unfold Need; omega
  unfold Local
  match xs with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ => simp [Scan, h, hn, hs, hz, shift, shift']

private theorem required {p q r : Nat} (h : Need p q r) (xs : List UInt8) :
    Scan p q r xs ↔ ∃ b ys, xs = b :: ys ∧ Cont b ∧ Second p b.toNat ∧ Scan b.toNat p q ys := by
  cases xs with
  | nil => simp [Scan, h]
  | cons b ys =>
    simp [Scan, h]
    constructor
    · exact fun g => ⟨b, ys, ⟨rfl, rfl⟩, g.2⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, g⟩
      exact ⟨Or.inl g.1.2, g⟩

private theorem start (a : UInt8) (xs : List UInt8) : Local (a :: xs) ↔
    (a.toNat < 128 ∨ 194 ≤ a.toNat ∧ a.toNat ≤ 244) ∧ Scan a.toNat 0 0 xs := by
  simp [Local, Scan, Second, Need, Cont]
  rw [← and_assoc, and_congr_left_iff]
  intro _
  omega

private theorem three_iff (a b : UInt8) : Three a b ↔
    (224 ≤ a.toNat ∧ a.toNat < 240) ∧ Cont b ∧ Second a.toNat b.toNat := by
  unfold Three Cont Second
  omega

private theorem four_iff (a b : UInt8) : Four a b ↔
    (240 ≤ a.toNat ∧ a.toNat < 245) ∧ Cont b ∧ Second a.toNat b.toNat := by
  unfold Four Cont Second
  omega

private theorem sound (xs : List UInt8) (h : Local xs) : Valid xs := by
  cases xs with
  | nil => exact .nil
  | cons a xs =>
    obtain ⟨ha, h⟩ := (start a xs).mp h
    rcases ha with ha | ha
    · exact .ascii ha (sound xs ((clean (by unfold Need; omega) xs).mp h))
    obtain ⟨b, ys, rfl, hb, ab, h⟩ := (required (by unfold Need; omega) xs).mp h
    unfold Cont at hb
    by_cases ht : a.toNat < 224
    · exact .two ⟨ha.1, ht⟩ hb (sound ys ((clean (by unfold Need; omega) ys).mp h))
    obtain ⟨c, zs, rfl, hc, _, h⟩ := (required (by unfold Need; omega) ys).mp h
    unfold Cont at hc
    by_cases hf : a.toNat < 240
    · exact .three ((three_iff a b).mpr ⟨by omega, hb, ab⟩) hc (sound zs ((clean (by unfold Need; omega) zs).mp h))
    obtain ⟨d, ws, rfl, hd, _, h⟩ := (required (by unfold Need; omega) zs).mp h
    unfold Cont at hd
    exact .four ((four_iff a b).mpr ⟨by omega, hb, ab⟩) hc hd (sound ws ((clean (by unfold Need; omega) ws).mp h))
termination_by xs.length

private theorem step {a b : UInt8} {q r : Nat} {xs : List UInt8}
    (h : Need a.toNat q r) (hb : Cont b) (hs : Second a.toNat b.toNat)
    (tail : Scan b.toNat a.toNat q xs) : Scan a.toNat q r (b :: xs) :=
  ⟨Or.inl hb.2, iff_of_true hb h, hs, tail⟩

private theorem complete {xs : List UInt8} (h : Valid xs) : Local xs := by
  induction h with
  | nil => simp [Local, Scan, Need]
  | ascii ha _ ih => exact (start _ _).mpr ⟨.inl ha, (clean (by unfold Need; omega) _).mpr ih⟩
  | two ha hb _ ih =>
    unfold Cont at hb
    apply (start _ _).mpr
    refine ⟨.inr (by omega), step (by unfold Need; omega) hb (by unfold Second; omega) ?_⟩
    exact (clean (by unfold Need; omega) _).mpr ih
  | three hab hc _ ih =>
    obtain ⟨ha, hb, hs⟩ := (three_iff _ _).mp hab
    unfold Cont at hb hc
    apply (start _ _).mpr
    refine ⟨.inr (by omega), step (by unfold Need; omega) hb hs ?_⟩
    refine step (by unfold Need; omega) hc (by unfold Second; omega) ?_
    exact (clean (by unfold Need; omega) _).mpr ih
  | four hab hc hd _ ih =>
    obtain ⟨ha, hb, hs⟩ := (four_iff _ _).mp hab
    unfold Cont at hb hc hd
    apply (start _ _).mpr
    refine ⟨.inr (by omega), step (by unfold Need; omega) hb hs ?_⟩
    refine step (by unfold Need; omega) hc (by unfold Second; omega) ?_
    refine step (by unfold Need; omega) hd (by unfold Second; omega) ?_
    exact (clean (by unfold Need; omega) _).mpr ih

theorem local_iff_valid (xs : List UInt8) : Local xs ↔ Valid xs :=
  ⟨sound xs, complete⟩

end FormLang.Utf8
