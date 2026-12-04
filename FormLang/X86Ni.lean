import FormLang.X86

/-!
# x86 tenant isolation through PCIDs and per-tenant page tables

Tenants run user code (`mov`, `add`, `ld`, `st`, `lfence`) on one x86 machine (`X86`).
A world switch loads the tenant's CR3 (its page-table root and PCID, no-flush bit set:
the TLB and paging-structure caches are **not** flushed), its registers, CPL 3 and its
PKRU. The tenant's page tables live in memory it owns but that is not mapped as data
(`Good`): every table entry reachable from its root is in its table pages, every leaf
maps its own data frames, and no leaf is global. User accesses to the kernel direct map
fault (its entries have `U = 0`; `ustep`).

Results.
* `x86_ni`: noninterference with timing included: each tenant's register results and
  full x86 costs (instructions, lines, loads, page-table writes, walks, …) are the same
  as if the other tenants had not run. PCID tagging suffices for the TLB and the
  paging-structure caches in this model (they have no capacity limit), and the
  hardware's A/D writes stay in the tenant's own table pages.
* `global_leaks`: a global leaf breaks it: another tenant's walk fills a `GTAG` entry
  that changes my TLB-miss count.

Limits: no data cache yet (`X86` has none); the TLB and paging-structure caches are
unbounded, so capacity eviction is not modeled; page tables are fixed modulo A/D bits.
-/

namespace FormLang.X86.Ni

/-! ## Entries equal up to the A and D bits -/

/-- Equal except possibly bits 5 (A) and 6 (D). -/
def Same (a b : Nat) : Prop := a / 128 = b / 128 ∧ a % 32 = b % 32

theorem Same.refl (a : Nat) : Same a a := ⟨rfl, rfl⟩
theorem Same.symm {a b : Nat} (h : Same a b) : Same b a := ⟨h.1.symm, h.2.symm⟩
theorem Same.trans {a b c : Nat} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem same_setA (e : Nat) : Same (setA e) e := by
  unfold setA aBit Same; split <;> simp_all <;> omega

theorem same_setD (e : Nat) : Same (setD e) e := by
  unfold setD dBit Same; split <;> simp_all <;> omega

theorem p52 : (2 : Nat) ^ 52 = 4503599627370496 := rfl
theorem p59 : (2 : Nat) ^ 59 = 576460752303423488 := rfl
theorem p63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl

theorem div128 (a d : Nat) : a / (128 * d) = a / 128 / d := (Nat.div_div_eq_div_mul a 128 d).symm

section
variable {a b : Nat} (h : Same a b)
include h
theorem same_present : present a = present b := by
  unfold Same at h; simp only [present]; rw [show a % 2 = b % 2 by omega]
theorem same_w : wBit a = wBit b := by
  unfold Same at h; simp only [wBit]; rw [show a / 2 % 2 = b / 2 % 2 by omega]
theorem same_u : uBit a = uBit b := by
  unfold Same at h; simp only [uBit]; rw [show a / 4 % 2 = b / 4 % 2 by omega]
theorem same_ps : psBit a = psBit b := by
  unfold Same at h; simp only [psBit]; rw [h.1]
theorem same_hi (d : Nat) : a / (128 * d) = b / (128 * d) := by
  unfold Same at h; rw [div128, div128, h.1]
theorem same_g : gBit a = gBit b := by
  simp only [gBit]; rw [show (256 : Nat) = 128 * 2 from rfl, same_hi h]
theorem same_xd : xdBit a = xdBit b := by
  have := same_hi h 72057594037927936
  simp only [xdBit, show (2:Nat) ^ 63 = 128 * 72057594037927936 from rfl, this]
theorem same_pk : pkOf a = pkOf b := by
  have := same_hi h 4503599627370496
  simp only [pkOf, show (2:Nat) ^ 59 = 128 * 4503599627370496 from rfl, this]
theorem same_mod52 : a % 2 ^ 52 / 128 = b % 2 ^ 52 / 128 := by
  have h1 : a % 2 ^ 52 / 128 = a / 128 % 2 ^ 45 := by
    rw [show (2:Nat) ^ 52 = 128 * 2 ^ 45 from rfl, Nat.mod_mul_right_div_self]
  have h2 : b % 2 ^ 52 / 128 = b / 128 % 2 ^ 45 := by
    rw [show (2:Nat) ^ 52 = 128 * 2 ^ 45 from rfl, Nat.mod_mul_right_div_self]
  rw [h1, h2, h.1]
theorem same_nb : nextBase a = nextBase b := by
  simp only [nextBase]
  rw [show (4096 : Nat) = 128 * 32 from rfl, div128, div128, same_mod52 h]
theorem same_big (c : Nat) : a % 2 ^ 52 / (128 * c) = b % 2 ^ 52 / (128 * c) := by
  rw [div128, div128, same_mod52 h]
end

theorem frame_facts (x va Q R : Nat) (hR : 4096 * Q * R = 2 ^ 52) (hx : x < 2 ^ 52) (hQ : 0 < Q) :
    (x / (4096 * Q) * (4096 * Q) + va % (4096 * Q) / 4096 * 4096) % 4096 = 0 ∧
    x / (4096 * Q) * (4096 * Q) + va % (4096 * Q) / 4096 * 4096 < 2 ^ 52 ∧
    ∀ o, o < 4096 → va % (4096 * Q) / 4096 * 4096 + o < 4096 * Q := by
  have hP : 0 < 4096 * Q := by omega
  have h1 : va % (4096 * Q) < 4096 * Q := Nat.mod_lt _ hP
  have h2 : va % (4096 * Q) / 4096 < Q := by
    exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.mul_comm Q]; exact h1)
  have h3 : (va % (4096 * Q) / 4096 + 1) * 4096 ≤ Q * 4096 := Nat.mul_le_mul_right _ h2
  have h4 : x / (4096 * Q) < R := by
    rw [Nat.div_lt_iff_lt_mul hP, Nat.mul_comm, hR]; exact hx
  have h5 : (x / (4096 * Q) + 1) * (4096 * Q) ≤ R * (4096 * Q) := Nat.mul_le_mul_right _ h4
  have h6 : R * (4096 * Q) = 2 ^ 52 := by rw [Nat.mul_comm]; exact hR
  refine ⟨?_, ?_, ?_⟩
  · rw [show x / (4096 * Q) * (4096 * Q) = (x / (4096 * Q) * Q) * 4096 by rw [Nat.mul_comm 4096 Q, Nat.mul_assoc]]
    omega
  · rw [Nat.add_mul, Nat.one_mul] at h5
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [Nat.mul_comm Q 4096] at h3
    omega
  · intro o ho; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm Q 4096] at h3; omega

section Tables
variable {Tn : Type} (own : Nat → Tn) (isPT : Nat → Bool) (T : Nat → Nat)

/-- `[f, f + sz)` is data of `u` (owned by `u`, not page-table memory). -/
def Dat (u : Tn) (f sz : Nat) : Prop := ∀ o, o < sz → own (f + o) = u ∧ isPT (f + o) = false

/-- Well-formed tables of `u` (static, on the A/D-free contents `T`): the level-`l` table
at `b` lies in `u`'s table pages, and every present entry is non-global and maps `u`'s
data frames (leaves) or a well-formed next table. -/
def Good (u : Tn) : Nat → Nat → Prop
  | l, b => ∀ i, i < 512 → isPT (b + i) = true ∧ own (b + i) = u ∧
    (present (T (b + i)) = true → gBit (T (b + i)) = false ∧
      match l with
      | 0 => Dat own isPT u (nextBase (T (b + i))) 4096
      | l + 1 =>
        if (l + 1 = 1 ∨ l + 1 = 2) ∧ psBit (T (b + i)) = true then
          Dat own isPT u (T (b + i) % 2 ^ 52 / 2 ^ (12 + 9 * (l + 1)) * 2 ^ (12 + 9 * (l + 1)))
            (2 ^ (12 + 9 * (l + 1)))
        else Good u l (nextBase (T (b + i))))

/-- Table memory agrees with `T` up to A/D bits. -/
def MInv (m : Nat → Nat) : Prop := ∀ a, isPT a = true → Same (m a) (T a)

/-- `m'` differs from `m` only by A/D bits in `u`'s table pages. -/
def MStep (u : Tn) (m m' : Nat → Nat) : Prop :=
  ∀ a, m' a = m a ∨ (isPT a = true ∧ own a = u ∧ Same (m' a) (m a))

/-- A good leaf: `u`'s 4 KiB data frame, non-global, aligned, in range, entry in `u`'s
tables. -/
def LGood (u : Tn) (L : Leaf) : Prop :=
  Dat own isPT u L.frame 4096 ∧ L.g = false ∧ L.frame % 4096 = 0 ∧ L.frame < 2 ^ 52 ∧
    isPT L.addr = true ∧ own L.addr = u

theorem idx_lt (va l : Nat) : idx va l < 512 := Nat.mod_lt _ (by decide)

theorem mstep_refl (u : Tn) (m : Nat → Nat) : MStep own isPT u m m := fun _ => Or.inl rfl

theorem mstep_trans {u : Tn} {m1 m2 m3 : Nat → Nat} (h1 : MStep own isPT u m1 m2)
    (h2 : MStep own isPT u m2 m3) : MStep own isPT u m1 m3 := fun a => by
  rcases h2 a with h | ⟨p, o, s⟩
  · rcases h1 a with h' | ⟨p', o', s'⟩
    · exact Or.inl (h.trans h')
    · exact Or.inr ⟨p', o', h ▸ s'⟩
  · rcases h1 a with h' | ⟨p', o', s'⟩
    · exact Or.inr ⟨p, o, h' ▸ s⟩
    · exact Or.inr ⟨p, o, s.trans s'⟩

theorem mstep_upd {u : Tn} {m : Nat → Nat} {a v : Nat} (hp : isPT a = true) (ho : own a = u)
    (hs : Same v (m a)) : MStep own isPT u m (upd m a v) := fun x => by
  simp only [upd]; by_cases hx : x = a
  · subst hx; exact Or.inr ⟨hp, ho, by simpa using hs⟩
  · left; simp [hx]

theorem minv_step {u : Tn} {m m' : Nat → Nat} (hI : MInv isPT T m) (h : MStep own isPT u m m') :
    MInv isPT T m' := fun a ha => by
  rcases h a with e | ⟨_, _, s⟩
  · rw [e]; exact hI a ha
  · exact s.trans (hI a ha)

/-- `m1` and `m2` agree on everything `u` owns. -/
def Agree (u : Tn) (m1 m2 : Nat → Nat) : Prop := ∀ a, own a = u → m1 a = m2 a

theorem agree_upd {u : Tn} {m1 m2 : Nat → Nat} (h : Agree own u m1 m2) (a v : Nat) :
    Agree own u (upd m1 a v) (upd m2 a v) := fun x hx => by
  simp only [upd]; split
  · rfl
  · exact h x hx

theorem large_dat {u : Tn} {e Te va : Nat} (hs : Same e Te) (n : Nat) (hn : n = 21 ∨ n = 30)
    (hd : Dat own isPT u (Te % 2 ^ 52 / 2 ^ n * 2 ^ n) (2 ^ n)) :
    let f := e % 2 ^ 52 / 2 ^ n * 2 ^ n + va % 2 ^ n / 4096 * 4096
    Dat own isPT u f 4096 ∧ f % 4096 = 0 ∧ f < 2 ^ 52 := by
  intro f
  have hb : e % 2 ^ 52 / 2 ^ n = Te % 2 ^ 52 / 2 ^ n := by
    rcases hn with rfl | rfl
    · exact same_big hs 16384
    · exact same_big hs 8388608
  have key : ∃ Q R, 2 ^ n = 4096 * Q ∧ 4096 * Q * R = 2 ^ 52 ∧ 0 < Q := by
    rcases hn with rfl | rfl
    · exact ⟨512, 2147483648, rfl, rfl, by decide⟩
    · exact ⟨262144, 4194304, rfl, rfl, by decide⟩
  obtain ⟨Q, R, hQ, hR, hQ0⟩ := key
  have hx : e % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  obtain ⟨f1, f2, f3⟩ := frame_facts (e % 2 ^ 52) va Q R hR hx hQ0
  rw [← hQ] at f1 f2 f3
  refine ⟨fun o ho => ?_, f1, f2⟩
  have := hd _ (f3 o ho)
  simp only [f]; rw [hb, Nat.add_assoc]; exact this

theorem nb_facts (e : Nat) : nextBase e % 4096 = 0 ∧ nextBase e < 2 ^ 52 := by
  unfold nextBase
  have := Nat.mod_lt e (show 0 < 2 ^ 52 by decide)
  constructor
  · exact Nat.mul_mod_left _ _
  · exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) this

/-- The walk on good tables: it changes only `u`'s table entries (A bits), returns good
leaves, and depends only on `u`'s memory. -/
theorem walk_good (u : Tn) (va : Nat) : ∀ l b w uu x m, Good own isPT T u l b → MInv isPT T m →
    MStep own isPT u m (walkL va l b w uu x m).2.2 ∧
    (∀ L, (walkL va l b w uu x m).1 = some L → LGood own isPT u L) ∧
    (∀ m2, Agree own u m m2 → (walkL va l b w uu x m2).1 = (walkL va l b w uu x m).1 ∧
      (walkL va l b w uu x m2).2.1 = (walkL va l b w uu x m).2.1 ∧
      Agree own u (walkL va l b w uu x m).2.2 (walkL va l b w uu x m2).2.2) := by
  intro l
  induction l with
  | zero =>
    intro b w uu x m hG hI
    obtain ⟨hp, ho, hT⟩ := hG (idx va 0) (idx_lt va 0)
    have hS := hI _ hp
    refine ⟨?_, ?_, ?_⟩
    · rw [walkL]; simp only []; split
      · exact mstep_upd own isPT hp ho (same_setA _)
      · exact mstep_refl own isPT u m
    · intro L hL; rw [walkL] at hL; simp only [] at hL; split at hL
      · next hpr =>
        obtain ⟨hg, hd⟩ := hT (by rw [← same_present hS]; exact hpr)
        simp only [Option.some.injEq] at hL; subst hL
        refine ⟨?_, ?_, (nb_facts _).1, (nb_facts _).2, hp, ho⟩
        · rw [same_nb hS]; exact hd
        · rw [same_g hS]; exact hg
      · simp at hL
    · intro m2 hA
      have e2 : m2 (b + idx va 0) = m (b + idx va 0) := (hA _ ho).symm
      rw [walkL, walkL]; simp only [e2]; split
      · exact ⟨rfl, rfl, agree_upd own hA _ _⟩
      · exact ⟨rfl, rfl, hA⟩
  | succ l ih =>
    intro b w uu x m hG hI
    obtain ⟨hp, ho, hT⟩ := hG (idx va (l + 1)) (idx_lt va (l + 1))
    have hS := hI _ hp
    have hI1 : MInv isPT T (upd m (b + idx va (l + 1)) (setA (m (b + idx va (l + 1))))) :=
      minv_step own isPT T hI (mstep_upd own isPT hp ho (same_setA _))
    by_cases hpr : present (m (b + idx va (l + 1))) = true
    · obtain ⟨hg, hd⟩ := hT (by rw [← same_present hS]; exact hpr)
      have hps := same_ps hS
      by_cases hc : (l + 1 = 1 ∨ l + 1 = 2) ∧ psBit (m (b + idx va (l + 1))) = true
      · have hc' : (l + 1 = 1 ∨ l + 1 = 2) ∧ psBit (T (b + idx va (l + 1))) = true := by
          rw [← hps]; exact hc
        dsimp only at hd; rw [if_pos hc'] at hd
        have hn : 12 + 9 * (l + 1) = 21 ∨ 12 + 9 * (l + 1) = 30 := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [walkL]; simp only [hpr, if_true, if_pos hc]
          exact mstep_upd own isPT hp ho (same_setA _)
        · intro L hL; rw [walkL] at hL; simp only [hpr, if_true, if_pos hc, Option.some.injEq] at hL
          subst hL
          obtain ⟨d1, d2, d3⟩ := large_dat own isPT (va := va) hS _ hn hd
          exact ⟨d1, by rw [same_g hS]; exact hg, d2, d3, hp, ho⟩
        · intro m2 hA
          have e2 : m2 (b + idx va (l + 1)) = m (b + idx va (l + 1)) := (hA _ ho).symm
          rw [walkL, walkL]; simp only [e2, hpr, if_true, if_pos hc]
          refine ⟨?_, ?_, agree_upd own hA _ _⟩ <;> trivial
      · have hc' : ¬((l + 1 = 1 ∨ l + 1 = 2) ∧ psBit (T (b + idx va (l + 1))) = true) := by
          rw [← hps]; exact hc
        dsimp only at hd; rw [if_neg hc'] at hd
        rw [← same_nb hS] at hd
        obtain ⟨i1, i2, i3⟩ := ih (nextBase (m (b + idx va (l + 1)))) (w && wBit (m (b + idx va (l + 1))))
          (uu && uBit (m (b + idx va (l + 1)))) (x || xdBit (m (b + idx va (l + 1)))) _ hd hI1
        refine ⟨?_, ?_, ?_⟩
        · rw [walkL]; simp only [hpr, if_true, if_neg hc]
          refine mstep_trans own isPT (mstep_upd own isPT hp ho (same_setA _)) ?_
          exact i1
        · intro L hL; rw [walkL] at hL; simp only [hpr, if_true, if_neg hc] at hL
          exact i2 L (by simpa [upd] using hL)
        · intro m2 hA
          have e2 : m2 (b + idx va (l + 1)) = m (b + idx va (l + 1)) := (hA _ ho).symm
          obtain ⟨j1, j2, j3⟩ := i3 _ (agree_upd own hA (b + idx va (l + 1)) (setA (m (b + idx va (l + 1)))))
          rw [walkL, walkL]; simp only [e2, hpr, if_true, if_neg hc]
          exact ⟨j1, by rw [j2], j3⟩
    · have hpr' : present (m (b + idx va (l + 1))) = false := by simpa using hpr
      refine ⟨?_, ?_, ?_⟩
      · rw [walkL]; simp only [hpr']; exact mstep_refl own isPT u m
      · intro L hL; rw [walkL] at hL; simp [hpr'] at hL
      · intro m2 hA
        have e2 : m2 (b + idx va (l + 1)) = m (b + idx va (l + 1)) := (hA _ ho).symm
        rw [walkL, walkL]; simp only [e2, hpr']; exact ⟨rfl, rfl, hA⟩

/-- The prefix walk used to fill the paging-structure caches: it reaches only good tables
of `u` and depends only on `u`'s memory. -/
theorem pre_good (u : Tn) (va k : Nat) : ∀ l b w uu x m, Good own isPT T u l b → MInv isPT T m →
    (∀ r, pre m va k l b w uu x = some r → Good own isPT T u k r.1) ∧
    (∀ m2, Agree own u m m2 → pre m2 va k l b w uu x = pre m va k l b w uu x) := by
  intro l
  induction l with
  | zero =>
    intro b w uu x m hG _
    refine ⟨fun r hr => ?_, fun m2 _ => ?_⟩
    · rw [pre] at hr; split at hr
      · next h => subst h; simp only [Option.some.injEq] at hr; subst hr; exact hG
      · simp at hr
    · rw [pre, pre]
  | succ l ih =>
    intro b w uu x m hG hI
    obtain ⟨hp, ho, hT⟩ := hG (idx va (l + 1)) (idx_lt va (l + 1))
    have hS := hI _ hp
    refine ⟨fun r hr => ?_, fun m2 hA => ?_⟩
    · rw [pre] at hr
      by_cases hk : l + 1 = k
      · rw [if_pos hk] at hr; subst hk; simp only [Option.some.injEq] at hr; subst hr; exact hG
      · rw [if_neg hk] at hr; simp only [] at hr
        split at hr
        · next hc =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          obtain ⟨hd1, hd2⟩ := hT (by rw [← same_present hS]; exact hc.1)
          dsimp only at hd2
          have hc' : ¬((l + 1 = 1 ∨ l + 1 = 2) ∧ psBit (T (b + idx va (l + 1))) = true) := by
            rw [← same_ps hS]; rintro ⟨h1, h2⟩; simp only [h2] at hc; simp at hc; omega
          rw [if_neg hc', ← same_nb hS] at hd2
          exact (ih _ _ _ _ m hd2 hI).1 r hr
        · simp at hr
    · have e2 : m2 (b + idx va (l + 1)) = m (b + idx va (l + 1)) := (hA _ ho).symm
      rw [pre, pre]; simp only [e2]
      split
      · rfl
      · split
        · next hc =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          obtain ⟨hd1, hd2⟩ := hT (by rw [← same_present hS]; exact hc.1)
          dsimp only at hd2
          have hc' : ¬((l + 1 = 1 ∨ l + 1 = 2) ∧ psBit (T (b + idx va (l + 1))) = true) := by
            rw [← same_ps hS]; rintro ⟨h1, h2⟩; simp only [h2] at hc; simp at hc; omega
          rw [if_neg hc', ← same_nb hS] at hd2
          exact (ih _ _ _ _ m hd2 hI).2 m2 hA
        · rfl

end Tables

theorem fr_enc (L : Leaf) (d : Bool) (h1 : L.frame % 4096 = 0) (h2 : L.frame < 2 ^ 52) :
    fr (enc L d) = L.frame := by
  simp only [fr, nextBase, enc, p52, p59, p63] at *
  split <;> split <;> split <;> split <;> omega

theorem look_eq {t : Nat → Nat → Option Nat} (h : ∀ v, t GTAG v = none) (q v : Nat) :
    look t q v = t q v := by
  unfold look; split
  · next h' => exact h'.symm
  · next h' => rw [h', h]

theorem dat_add {Tn : Type} {own : Nat → Tn} {isPT : Nat → Bool} {u : Tn} {f : Nat}
    (h : Dat own isPT u f 4096) (va : Nat) : own (f + va % 4096) = u ∧ isPT (f + va % 4096) = false :=
  h _ (Nat.mod_lt _ (by decide))

/-! ## Tenants -/

/-- The tenant configuration: ownership and page-table pages of physical memory, the
A/D-free table contents `T`, each tenant's CR3 and PKRU. PCIDs are distinct and every
tenant's tables are good. -/
structure Cfg (Tn : Type) where
  own : Nat → Tn
  isPT : Nat → Bool
  T : Nat → Nat
  cr3 : Tn → Nat
  pk : Tn → Nat
  pcid_inj : ∀ u v, cr3 u % 4096 = cr3 v % 4096 → u = v
  /-- Page coloring of the data cache: addresses in the same set have the same owner. -/
  colored : ∀ a b, cset a = cset b → own a = own b
  good : ∀ u, Good own isPT T u 3 (cr3 u / 4096 * 4096)

variable {Tn : Type} (C : Cfg Tn)

def P (u : Tn) : Nat := C.cr3 u % 4096

/-- The hardware invariant: table memory matches `T` up to A/D bits; no global TLB entry;
every TLB entry under a tenant's PCID maps that tenant's data; every paging-structure-cache
entry under a tenant's PCID is a good table of that tenant. -/
def Inv (s : MSt) : Prop :=
  MInv C.isPT C.T s.mem ∧ (∀ v, s.tlb GTAG v = none) ∧
  (∀ u v e, s.tlb (P C u) v = some e → Dat C.own C.isPT u (fr e) 4096) ∧
  (∀ u k key r, s.psc (P C u) k key = some r → Good C.own C.isPT C.T u k r.1)

theorem pcid_of {s : MSt} {u : Tn} (h : s.cr3 = C.cr3 u) : pcid s = P C u := by
  simp only [pcid, P, h]

theorem P_lt (u : Tn) : P C u < 4096 := Nat.mod_lt _ (by decide)

theorem P_ne_G (u : Tn) : P C u ≠ GTAG := by have := P_lt C u; simp only [GTAG]; omega

theorem start_good {s : MSt} {u : Tn} (hI : Inv C s) (hc : s.cr3 = C.cr3 u) (va : Nat) :
    Good C.own C.isPT C.T u (start s va).1 (start s va).2.1 := by
  have hp := pcid_of C hc
  unfold start; rw [hp]
  split
  · next h => exact hI.2.2.2 u _ _ _ h
  · split
    · next h => exact hI.2.2.2 u _ _ _ h
    · split
      · next h => exact hI.2.2.2 u _ _ _ h
      · simp only [root, hc]; exact C.good u

theorem start_congr {s1 s2 : MSt} (hc : s1.cr3 = s2.cr3) (hp : s1.psc (pcid s1) = s2.psc (pcid s2))
    (va : Nat) : start s1 va = start s2 va := by
  unfold start; rw [hp]; simp only [root, hc]

theorem walkFrom_eq (s : MSt) (va : Nat) : walkFrom s va =
    walkL va (start s va).1 (start s va).2.1 (start s va).2.2.1 (start s va).2.2.2.1
      (start s va).2.2.2.2 s.mem := rfl

theorem allowed_congr {s1 s2 : MSt} (h1 : s1.cpl = s2.cpl) (h2 : s1.smap = s2.smap)
    (h3 : s1.ac = s2.ac) (h4 : s1.pkru = s2.pkru) : allowed s1 = allowed s2 := by
  funext wr w u pk; simp only [allowed, h1, h2, h3, h4]

/-- What translation does for the running tenant `u`: only A/D bits of `u`'s tables
change, a successful translation lands in `u`'s data, the TLB changes only under `u`'s
PCID and only with entries mapping `u`'s data. -/
theorem xlate_inv {s : MSt} {u : Tn} (hI : Inv C s) (hc : s.cr3 = C.cr3 u) (va : Nat) (wr : Bool)
    (hk : va < KBASE) :
    MStep C.own C.isPT u s.mem (xlate s va wr).2.2.2 ∧
    (∀ pa, (xlate s va wr).1 = some pa → C.own pa = u ∧ C.isPT pa = false) ∧
    (∀ q, q ≠ P C u → (xlate s va wr).2.1 q = s.tlb q) ∧
    (∀ x e, (xlate s va wr).2.1 (P C u) x = some e → Dat C.own C.isPT u (fr e) 4096) := by
  have hp := pcid_of C hc
  have hnk : ¬ KBASE ≤ va := by omega
  unfold xlate; rw [if_neg hnk]
  split
  · next hh =>
    refine ⟨mstep_refl _ _ u _, fun pa hpa => ?_, fun q _ => rfl, hI.2.2.1 u⟩
    simp only [] at hpa; split at hpa
    · simp only [Option.some.injEq] at hpa; subst hpa
      unfold hitOk at hh; rw [hp, look_eq hI.2.1] at hh
      rw [hp, look_eq hI.2.1]
      revert hh; cases hv : s.tlb (P C u) (vpn va) with
      | none => simp
      | some e => intro _; exact dat_add (hI.2.2.1 u _ e hv) va
    · simp at hpa
  · have hW := walk_good C.own C.isPT C.T u va _ _ (start s va).2.2.1 (start s va).2.2.2.1
      (start s va).2.2.2.2 s.mem (start_good C hI hc va) hI.1
    rw [← walkFrom_eq] at hW
    obtain ⟨w1, w2, -⟩ := hW
    unfold xmiss
    generalize walkFrom s va = r at w1 w2
    rcases r with ⟨_ | L, c, m⟩ <;> dsimp only at w1 w2 ⊢
    · exact ⟨w1, fun pa h => by simp at h, fun q _ => rfl, hI.2.2.1 u⟩
    · obtain ⟨l1, l2, l3, l4, l5, l6⟩ := w2 L rfl
      split
      · refine ⟨?_, ?_, ?_, ?_⟩
        · cases wr
          · exact w1
          · exact mstep_trans _ _ w1 (mstep_upd _ _ l5 l6 (same_setD _))
        · intro pa hpa; simp only [Option.some.injEq] at hpa; subst hpa; exact dat_add l1 va
        · intro q hq; simp only [l2, Bool.false_eq_true, if_false, hp]
          funext v; rw [if_neg (by rintro ⟨h, -⟩; exact hq h)]
        · intro x e he; simp only [l2, Bool.false_eq_true, if_false, hp] at he
          split at he
          · simp only [Option.some.injEq] at he; subst he; rw [fr_enc L _ l3 l4]; exact l1
          · exact hI.2.2.1 u x e he
      · exact ⟨w1, fun pa h => by simp at h, fun q _ => rfl, hI.2.2.1 u⟩

/-- Translation for the running tenant depends only on its own view: its memory, its
TLB and paging-structure-cache slices, and its CPU context. -/
theorem xlate_congr {s1 s2 : MSt} {u : Tn} (hI1 : Inv C s1) (hI2 : Inv C s2)
    (hc1 : s1.cr3 = C.cr3 u) (hc2 : s2.cr3 = C.cr3 u) (hal : allowed s1 = allowed s2)
    (ht : s1.tlb (P C u) = s2.tlb (P C u)) (hps : s1.psc (P C u) = s2.psc (P C u))
    (hA : Agree C.own u s1.mem s2.mem) (va : Nat) (wr : Bool) (hk : va < KBASE) :
    (xlate s2 va wr).1 = (xlate s1 va wr).1 ∧ (xlate s2 va wr).2.2.1 = (xlate s1 va wr).2.2.1 ∧
    (xlate s1 va wr).2.1 (P C u) = (xlate s2 va wr).2.1 (P C u) ∧
    Agree C.own u (xlate s1 va wr).2.2.2 (xlate s2 va wr).2.2.2 := by
  have hp1 := pcid_of C hc1
  have hp2 := pcid_of C hc2
  have hnk : ¬ KBASE ≤ va := by omega
  have hh : hitOk s2 va wr = hitOk s1 va wr := by
    unfold hitOk; rw [hp1, hp2, look_eq hI1.2.1, look_eq hI2.2.1, ht]
  unfold xlate; rw [if_neg hnk, if_neg hnk, hh]
  split
  · simp only [hp1, hp2, look_eq hI1.2.1, look_eq hI2.2.1, ht, hal]
    exact ⟨trivial, trivial, trivial, hA⟩
  · have hst : start s1 va = start s2 va := start_congr (hc1.trans hc2.symm) (by rw [hp1, hp2, hps]) va
    obtain ⟨-, w2, w3⟩ := walk_good C.own C.isPT C.T u va _ _ (start s1 va).2.2.1 (start s1 va).2.2.2.1
      (start s1 va).2.2.2.2 s1.mem (start_good C hI1 hc1 va) hI1.1
    obtain ⟨j1, j2, j3⟩ := w3 s2.mem hA
    unfold xmiss
    rw [walkFrom_eq, walkFrom_eq, ← hst]
    generalize walkL va (start s1 va).1 (start s1 va).2.1 (start s1 va).2.2.1 (start s1 va).2.2.2.1
      (start s1 va).2.2.2.2 s1.mem = r1 at w2 j1 j2 j3
    generalize walkL va (start s1 va).1 (start s1 va).2.1 (start s1 va).2.2.1 (start s1 va).2.2.2.1
      (start s1 va).2.2.2.2 s2.mem = r2 at j1 j2 j3
    rcases r1 with ⟨o1, c1, m1⟩
    rcases r2 with ⟨o2, c2, m2⟩
    dsimp only at w2 j1 j2 j3 ⊢
    subst j1 j2
    rcases o2 with _ | L
    · exact ⟨rfl, rfl, ht, j3⟩
    · obtain ⟨-, l2, -, -, -, l6⟩ := w2 L rfl
      dsimp only
      rw [hal]
      split
      · have e : m2 L.addr = m1 L.addr := (j3 _ l6).symm
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [l2, Bool.false_eq_true, if_false, hp1, hp2, e, ht]
        · cases wr
          · exact j3
          · simp only [if_true, e]; exact agree_upd _ j3 _ _
      · exact ⟨rfl, rfl, ht, j3⟩

theorem fillPsc_inv {s : MSt} {u : Tn} (hI : Inv C s) (hc : s.cr3 = C.cr3 u) (va : Nat) :
    (∀ q, q ≠ P C u → fillPsc s va q = s.psc q) ∧
    (∀ k key r, fillPsc s va (P C u) k key = some r → Good C.own C.isPT C.T u k r.1) := by
  have hp := pcid_of C hc
  unfold fillPsc; split
  · exact ⟨fun _ _ => rfl, hI.2.2.2 u⟩
  · rw [hp]
    refine ⟨fun q hq => funext fun k => funext fun key => by dsimp only; rw [if_neg (by omega)], ?_⟩
    intro k key r hr
    dsimp only at hr
    split at hr
    · split at hr
      · next p hpre =>
        simp only [Option.some.injEq] at hr; subst hr
        have hG : Good C.own C.isPT C.T u 3 (root s) := by simp only [root, hc]; exact C.good u
        exact (pre_good C.own C.isPT C.T u va k 3 _ true true false s.mem hG hI.1).1 _ hpre
      · exact hI.2.2.2 u _ _ _ hr
    · exact hI.2.2.2 u _ _ _ hr

theorem fillPsc_congr {s1 s2 : MSt} {u : Tn} (hI1 : Inv C s1) (hc1 : s1.cr3 = C.cr3 u)
    (hc2 : s2.cr3 = C.cr3 u) (hps : s1.psc (P C u) = s2.psc (P C u))
    (hA : Agree C.own u s1.mem s2.mem) (va : Nat) :
    fillPsc s1 va (P C u) = fillPsc s2 va (P C u) := by
  have hp1 := pcid_of C hc1
  have hp2 := pcid_of C hc2
  have hG : Good C.own C.isPT C.T u 3 (root s1) := by simp only [root, hc1]; exact C.good u
  have hr : root s2 = root s1 := by simp only [root, hc1, hc2]
  unfold fillPsc; split
  · exact hps
  · rw [hp1, hp2, hr]; funext k key; dsimp only
    rw [(pre_good C.own C.isPT C.T u va k 3 _ true true false s1.mem hG hI1.1).2 s2.mem hA, hps]

/-- `Inv` is re-established when tenant `u` changes only its own TLB and cache slices
with good entries and keeps table memory equal to `T` up to A/D bits. -/
theorem inv_of {s t : MSt} {u : Tn} (hI : Inv C s) (hm : MInv C.isPT C.T t.mem)
    (ht : ∀ q, q ≠ P C u → t.tlb q = s.tlb q)
    (ht' : ∀ x e, t.tlb (P C u) x = some e → Dat C.own C.isPT u (fr e) 4096)
    (hc : ∀ q, q ≠ P C u → t.psc q = s.psc q)
    (hc' : ∀ k key r, t.psc (P C u) k key = some r → Good C.own C.isPT C.T u k r.1) : Inv C t := by
  refine ⟨hm, fun x => by rw [ht _ (P_ne_G C u).symm]; exact hI.2.1 x, fun w x e he => ?_,
    fun w k key r hr => ?_⟩
  · by_cases h : P C w = P C u
    · rw [C.pcid_inj w u h]; rw [h] at he; exact ht' x e he
    · rw [ht _ h] at he; exact hI.2.2.1 w x e he
  · by_cases h : P C w = P C u
    · rw [C.pcid_inj w u h]; rw [h] at hr; exact hc' k key r hr
    · rw [hc _ h] at hr; exact hI.2.2.2 w k key r hr

/-! ## User steps -/

/-- User-mode instructions a tenant may run. -/
inductive UInsn
  | mov (rd v : Nat)
  | add (rd a b : Nat)
  | ld (rd ra : Nat)
  | st (ra rs : Nat)
  | lfence

/-- One user instruction. Kernel addresses (`≥ KBASE`) fault for user code (the direct
map's entries are supervisor-only); the fault costs one instruction. -/
def ustep0 : UInsn → MSt → MSt × Cost Res
  | .mov rd v, s => step (.mov rd v) s
  | .add rd a b, s => step (.add rd a b) s
  | .ld rd ra, s => if KBASE ≤ s.reg ra then (s, cv 1 0 0 0 0 0 0 0) else step (.ld rd ra) s
  | .st ra rs, s => if KBASE ≤ s.reg ra then (s, cv 1 0 0 0 0 0 0 0) else step (.st ra rs) s
  | .lfence, s => step .lfence s

/-- User steps touch only registers, memory, the TLB and the paging-structure caches. -/
theorem ustep0_ctx (i : UInsn) (s : MSt) :
    (ustep0 i s).1.cr3 = s.cr3 ∧ (ustep0 i s).1.cpl = s.cpl ∧ (ustep0 i s).1.pkru = s.pkru ∧
    (ustep0 i s).1.smap = s.smap ∧ (ustep0 i s).1.ac = s.ac := by
  cases i <;> simp only [ustep0, step] <;> (repeat' split) <;> simp

theorem mstep_frame {Tn : Type} {own : Nat → Tn} {isPT : Nat → Bool} {u : Tn} {m m' : Nat → Nat}
    (h : MStep own isPT u m m') (a : Nat) (ha : own a ≠ u) : m' a = m a := by
  rcases h a with e | ⟨_, o, _⟩
  · exact e
  · exact absurd o ha

/-- A user step of the running tenant `v` keeps the invariant, changes memory only at
addresses `v` owns, and changes the TLB and caches only under `v`'s PCID. -/
theorem ustep0_inv (i : UInsn) {s : MSt} {v : Tn} (hI : Inv C s) (hc : s.cr3 = C.cr3 v) :
    Inv C (ustep0 i s).1 ∧ (∀ a, C.own a ≠ v → (ustep0 i s).1.mem a = s.mem a) ∧
    (∀ q, q ≠ P C v → (ustep0 i s).1.tlb q = s.tlb q ∧ (ustep0 i s).1.psc q = s.psc q) := by
  have triv : Inv C s ∧ (∀ a, C.own a ≠ v → s.mem a = s.mem a) ∧
      (∀ q, q ≠ P C v → s.tlb q = s.tlb q ∧ s.psc q = s.psc q) :=
    ⟨hI, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have tl : ∀ x e, s.tlb (P C v) x = some e → Dat C.own C.isPT v (fr e) 4096 := hI.2.2.1 v
  cases i with
  | mov rd x => exact triv
  | add rd a b => exact triv
  | lfence => exact triv
  | ld rd ra =>
    simp only [ustep0]; split
    · exact triv
    · next hk =>
      obtain ⟨x1, x2, x3, x4⟩ := xlate_inv C hI hc (s.reg ra) false (by omega)
      obtain ⟨f1, f2⟩ := fillPsc_inv C hI hc (s.reg ra)
      simp only [step]
      generalize xlate s (s.reg ra) false = X at x1 x2 x3 x4
      rcases X with ⟨_ | pa, t, w, m⟩ <;> dsimp only at x1 x2 x3 x4 ⊢
      all_goals exact ⟨inv_of C hI (minv_step _ _ _ hI.1 x1) x3 x4 f1 f2,
        mstep_frame x1, fun q hq => ⟨x3 q hq, f1 q hq⟩⟩
  | st ra rs =>
    simp only [ustep0]; split
    · exact triv
    · next hk =>
      obtain ⟨x1, x2, x3, x4⟩ := xlate_inv C hI hc (s.reg ra) true (by omega)
      obtain ⟨f1, f2⟩ := fillPsc_inv C hI hc (s.reg ra)
      simp only [step]
      generalize xlate s (s.reg ra) true = X at x1 x2 x3 x4
      rcases X with ⟨_ | pa, t, w, m⟩ <;> dsimp only at x1 x2 x3 x4 ⊢
      · exact ⟨inv_of C hI (minv_step _ _ _ hI.1 x1) x3 x4 f1 f2,
          mstep_frame x1, fun q hq => ⟨x3 q hq, f1 q hq⟩⟩
      · obtain ⟨po, pp⟩ := x2 pa rfl
        have hm : MInv C.isPT C.T (upd m pa (s.reg rs)) := fun a ha => by
          have hne : a ≠ pa := by rintro rfl; rw [pp] at ha; exact Bool.false_ne_true ha
          simp only [upd, if_neg hne]; exact minv_step _ _ _ hI.1 x1 a ha
        refine ⟨inv_of C hI hm x3 x4 f1 f2, fun a ha => ?_,
          fun q hq => ⟨x3 q hq, f1 q hq⟩⟩
        have hne : a ≠ pa := by rintro rfl; exact ha po
        simp only [upd, if_neg hne]; exact mstep_frame x1 a ha

/-- The data cache changes only in sets of the running tenant's color. -/
theorem ustep0_dc (i : UInsn) {s : MSt} {v : Tn} (hI : Inv C s) (hc : s.cr3 = C.cr3 v)
    (a : Nat) (ha : C.own a ≠ v) : (ustep0 i s).1.dc (cset a) = s.dc (cset a) := by
  cases i with
  | mov rd x => rfl
  | add rd x y => rfl
  | lfence => rfl
  | ld rd ra =>
    simp only [ustep0]; split
    · rfl
    · next hk =>
      have x2 := (xlate_inv C hI hc (s.reg ra) false (by omega)).2.1
      simp only [step]
      generalize xlate s (s.reg ra) false = X at x2
      rcases X with ⟨_ | pa, t, w, m⟩ <;> dsimp only at x2 ⊢
      · have hne : cset a ≠ cset pa := fun h => ha ((C.colored a pa h).trans (x2 pa rfl).1)
        simp only [dcAcc, if_neg hk, dupd, if_neg hne]
  | st ra rs =>
    simp only [ustep0]; split
    · rfl
    · next hk =>
      have x2 := (xlate_inv C hI hc (s.reg ra) true (by omega)).2.1
      simp only [step]
      generalize xlate s (s.reg ra) true = X at x2
      rcases X with ⟨_ | pa, t, w, m⟩ <;> dsimp only at x2 ⊢
      · have hne : cset a ≠ cset pa := fun h => ha ((C.colored a pa h).trans (x2 pa rfl).1)
        simp only [dcAcc, if_neg hk, dupd, if_neg hne]

/-- Data-cache accesses at a tenant's own address agree when its colored sets agree. -/
theorem dc_congr {u : Tn} {d1 d2 : Nat → Option Nat}
    (hd : ∀ a, C.own a = u → d1 (cset a) = d2 (cset a)) {pa : Nat} (hp : C.own pa = u) :
    dmissOf d1 pa = dmissOf d2 pa ∧ ∀ a, C.own a = u →
      dupd d1 (cset pa) (some (ctag pa)) (cset a) = dupd d2 (cset pa) (some (ctag pa)) (cset a) := by
  refine ⟨by simp only [dmissOf, hd pa hp], fun a ha => ?_⟩
  simp only [dupd]; split
  · rfl
  · exact hd a ha

/-- Tenant `u`'s view of the machine: its memory, its TLB and paging-structure-cache
slices, and the data-cache sets of its color. -/
def Lo (u : Tn) (s1 s2 : MSt) : Prop :=
  Agree C.own u s1.mem s2.mem ∧ s1.tlb (P C u) = s2.tlb (P C u) ∧ s1.psc (P C u) = s2.psc (P C u) ∧
  ∀ a, C.own a = u → s1.dc (cset a) = s2.dc (cset a)

theorem Lo.refl (u : Tn) (s : MSt) : Lo C u s s := ⟨fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Lo.symm {u : Tn} {s1 s2 : MSt} (h : Lo C u s1 s2) : Lo C u s2 s1 :=
  ⟨fun a ha => (h.1 a ha).symm, h.2.1.symm, h.2.2.1.symm, fun a ha => (h.2.2.2 a ha).symm⟩
theorem Lo.trans {u : Tn} {s1 s2 s3 : MSt} (h : Lo C u s1 s2) (h' : Lo C u s2 s3) : Lo C u s1 s3 :=
  ⟨fun a ha => (h.1 a ha).trans (h'.1 a ha), h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1,
    fun a ha => (h.2.2.2 a ha).trans (h'.2.2.2 a ha)⟩

/-- Another tenant's step leaves `u`'s view unchanged. -/
theorem ustep0_other (i : UInsn) {s : MSt} {u v : Tn} (hI : Inv C s) (hc : s.cr3 = C.cr3 v)
    (hne : v ≠ u) : Lo C u (ustep0 i s).1 s := by
  obtain ⟨-, h2, h3⟩ := ustep0_inv C i hI hc
  have hq : P C u ≠ P C v := fun h => hne (C.pcid_inj u v h).symm
  exact ⟨fun a ha => h2 a (by rw [ha]; exact Ne.symm hne), (h3 _ hq).1, (h3 _ hq).2,
    fun a ha => ustep0_dc C i hI hc a (by rw [ha]; exact Ne.symm hne)⟩

/-- The running tenant's step depends only on its view and its context: equal costs,
registers and views afterwards. -/
theorem ustep0_congr (i : UInsn) {s1 s2 : MSt} {u : Tn} (hI1 : Inv C s1) (hI2 : Inv C s2)
    (hc1 : s1.cr3 = C.cr3 u) (hc2 : s2.cr3 = C.cr3 u) (hr : s1.reg = s2.reg)
    (hal : allowed s1 = allowed s2) (hL : Lo C u s1 s2) :
    (ustep0 i s1).2 = (ustep0 i s2).2 ∧ (ustep0 i s1).1.reg = (ustep0 i s2).1.reg ∧
    Lo C u (ustep0 i s1).1 (ustep0 i s2).1 := by
  obtain ⟨hA, ht, hps, hd⟩ := hL
  cases i with
  | mov rd x => exact ⟨rfl, by simp only [ustep0, step, hr], hA, ht, hps, hd⟩
  | add rd a b => exact ⟨rfl, by simp only [ustep0, step, hr], hA, ht, hps, hd⟩
  | lfence => exact ⟨rfl, hr, hA, ht, hps, hd⟩
  | ld rd ra =>
    simp only [ustep0, ← hr]; split
    · exact ⟨rfl, hr, hA, ht, hps, hd⟩
    · next hk =>
      obtain ⟨x1, x2, x3, x4⟩ := xlate_congr C hI1 hI2 hc1 hc2 hal ht hps hA (s1.reg ra) false (by omega)
      have hpa := (xlate_inv C hI1 hc1 (s1.reg ra) false (by omega)).2.1
      have hf := fillPsc_congr C hI1 hc1 hc2 hps hA (s1.reg ra)
      simp only [step, ← hr]
      generalize xlate s1 (s1.reg ra) false = X1 at x1 x2 x3 x4 hpa
      generalize xlate s2 (s1.reg ra) false = X2 at x1 x2 x3 x4
      rcases X1 with ⟨o1, t1, w1, m1⟩
      rcases X2 with ⟨o2, t2, w2, m2⟩
      dsimp only at x1 x2 x3 x4 hpa ⊢
      subst x1 x2
      rcases o2 with _ | pa
      · exact ⟨rfl, rfl, x4, x3, hf, hd⟩
      · obtain ⟨d1, d2⟩ := dc_congr C hd (hpa pa rfl).1
        refine ⟨?_, ?_, x4, x3, hf, ?_⟩
        · show _ + cd (dcMiss s1 _ pa) = _ + cd (dcMiss s2 _ pa)
          simp only [dcMiss, if_neg hk, d1]
        · show upd s1.reg rd (m1 pa) = upd s1.reg rd (m2 pa)
          rw [x4 pa (hpa pa rfl).1]
        · intro a ha; simp only [dcAcc, if_neg hk]; exact d2 a ha
  | st ra rs =>
    simp only [ustep0, ← hr]; split
    · exact ⟨rfl, hr, hA, ht, hps, hd⟩
    · next hk =>
      obtain ⟨x1, x2, x3, x4⟩ := xlate_congr C hI1 hI2 hc1 hc2 hal ht hps hA (s1.reg ra) true (by omega)
      have hpa := (xlate_inv C hI1 hc1 (s1.reg ra) true (by omega)).2.1
      have hf := fillPsc_congr C hI1 hc1 hc2 hps hA (s1.reg ra)
      simp only [step, ← hr]
      generalize xlate s1 (s1.reg ra) true = X1 at x1 x2 x3 x4 hpa
      generalize xlate s2 (s1.reg ra) true = X2 at x1 x2 x3 x4
      rcases X1 with ⟨o1, t1, w1, m1⟩
      rcases X2 with ⟨o2, t2, w2, m2⟩
      dsimp only at x1 x2 x3 x4 hpa ⊢
      subst x1 x2
      rcases o2 with _ | pa
      · exact ⟨rfl, rfl, x4, x3, hf, hd⟩
      · obtain ⟨d1, d2⟩ := dc_congr C hd (hpa pa rfl).1
        refine ⟨?_, rfl, agree_upd _ x4 _ _, x3, hf, ?_⟩
        · show _ + cd (dcMiss s1 _ pa) = _ + cd (dcMiss s2 _ pa)
          simp only [dcMiss, if_neg hk, d1]
        · intro a ha; simp only [dcAcc, if_neg hk]; exact d2 a ha

/-! ## Bounded TLB and paging-structure caches with eviction -/

/-- TLB capacity per PCID: direct-mapped, `NT` sets. -/
def NT : Nat := 64
/-- Paging-structure-cache capacity per PCID and level: direct-mapped, `NP` sets. -/
def NP : Nat := 16

/-- Eviction on fill: after an access to `va` under PCID `q`, every other entry of `q` in
the same set is evicted, in the TLB and in each paging-structure-cache level. So each
PCID holds at most `NT` TLB entries and `NP` entries per cache level. -/
def evict (q va : Nat) (s : MSt) : MSt :=
  { s with tlb := fun q' v => if q' = q ∧ v ≠ vpn va ∧ v % NT = vpn va % NT then none else s.tlb q' v, psc := fun q' k key => if q' = q ∧ key ≠ pkey va k ∧ key % NP = pkey va k % NP then none else s.psc q' k key }

/-- User steps on the bounded caches: the unbounded step, then eviction in the
accessed sets. -/
def ustep (i : UInsn) (s : MSt) : MSt × Cost Res :=
  match i with
  | .ld _ ra => (evict (pcid s) (s.reg ra) (ustep0 i s).1, (ustep0 i s).2)
  | .st ra _ => (evict (pcid s) (s.reg ra) (ustep0 i s).1, (ustep0 i s).2)
  | _ => ustep0 i s

theorem evict_inv (q va : Nat) {s : MSt} (hI : Inv C s) : Inv C (evict q va s) := by
  refine ⟨hI.1, fun x => ?_, fun w x e he => ?_, fun w k key r hr => ?_⟩
  · simp only [evict]; split
    · rfl
    · exact hI.2.1 x
  · simp only [evict] at he; split at he
    · exact absurd he (by simp)
    · exact hI.2.2.1 w x e he
  · simp only [evict] at hr; split at hr
    · exact absurd hr (by simp)
    · exact hI.2.2.2 w k key r hr

theorem evict_slice (q va q' : Nat) (s : MSt) (h : q' ≠ q) :
    (evict q va s).tlb q' = s.tlb q' ∧ (evict q va s).psc q' = s.psc q' := by
  refine ⟨funext fun v => ?_, funext fun k => funext fun key => ?_⟩ <;> simp [evict, h]

theorem evict_congr (q va q' : Nat) (s1 s2 : MSt) (ht : s1.tlb q' = s2.tlb q')
    (hp : s1.psc q' = s2.psc q') :
    (evict q va s1).tlb q' = (evict q va s2).tlb q' ∧ (evict q va s1).psc q' = (evict q va s2).psc q' := by
  refine ⟨funext fun v => ?_, funext fun k => funext fun key => ?_⟩
  · simp only [evict]; split
    · rfl
    · exact congrFun ht v
  · simp only [evict]; split
    · rfl
    · exact congrFun (congrFun hp k) key

/-- **Capacity.** After an access, the accessed TLB set of the PCID holds only the
accessed page, and each paging-structure-cache set only the accessed region. -/
theorem evict_bound (q va : Nat) (s : MSt) (v : Nat) (hv : v ≠ vpn va) (hs : v % NT = vpn va % NT) :
    (evict q va s).tlb q v = none := by simp [evict, hv, hs]

theorem evict_bound_psc (q va k key : Nat) (s : MSt) (hk : key ≠ pkey va k)
    (hs : key % NP = pkey va k % NP) : (evict q va s).psc q k key = none := by
  simp [evict, hk, hs]

/-- Eviction shared across PCIDs (a capacity-limited TLB that is not partitioned). -/
def evictShared (va : Nat) (s : MSt) : MSt :=
  { s with tlb := fun q' v => if v ≠ vpn va ∧ v % NT = vpn va % NT then none else s.tlb q' v }

/-- **Shared capacity leaks.** Tenant A (PCID 1) has page 0 cached. Tenant B (PCID 2)
touches page 64, in the same set. With shared eviction A's entry is gone (A's next
access walks: B's access pattern is visible in A's timing); with per-PCID eviction it
stays. -/
theorem shared_evict_leaks :
    let s : MSt := { reg := fun _ => 0, mem := fun _ => 0, cr3 := 8192 + 2, tlb := fun q v => if q = 1 ∧ v = 0 then some 7 else none, btb := fun _ => none, specCtrl := 0 }
    (evictShared (64 * 4096) s).tlb 1 0 = none ∧ (evict 2 (64 * 4096) s).tlb 1 0 = some 7 := by
  decide

theorem ustep_ctx (i : UInsn) (s : MSt) :
    (ustep i s).1.cr3 = s.cr3 ∧ (ustep i s).1.cpl = s.cpl ∧ (ustep i s).1.pkru = s.pkru ∧
    (ustep i s).1.smap = s.smap ∧ (ustep i s).1.ac = s.ac := by
  cases i <;> exact ustep0_ctx _ s

theorem ustep_inv (i : UInsn) {s : MSt} {v : Tn} (hI : Inv C s) (hc : s.cr3 = C.cr3 v) :
    Inv C (ustep i s).1 ∧ (∀ a, C.own a ≠ v → (ustep i s).1.mem a = s.mem a) ∧
    (∀ q, q ≠ P C v → (ustep i s).1.tlb q = s.tlb q ∧ (ustep i s).1.psc q = s.psc q) := by
  obtain ⟨a, b, c⟩ := ustep0_inv C i hI hc
  have hp := pcid_of C hc
  have ev : ∀ va, Inv C (evict (pcid s) va (ustep0 i s).1) ∧
      (∀ a, C.own a ≠ v → (evict (pcid s) va (ustep0 i s).1).mem a = s.mem a) ∧
      (∀ q, q ≠ P C v → (evict (pcid s) va (ustep0 i s).1).tlb q = s.tlb q ∧
        (evict (pcid s) va (ustep0 i s).1).psc q = s.psc q) := fun va =>
    ⟨evict_inv C _ _ a, b, fun q hq => by
      obtain ⟨t1, t2⟩ := evict_slice (pcid s) va q (ustep0 i s).1 (by rw [hp]; exact hq)
      exact ⟨t1.trans (c q hq).1, t2.trans (c q hq).2⟩⟩
  cases i with
  | ld rd ra => exact ev _
  | st ra rs => exact ev _
  | mov rd x => exact ⟨a, b, c⟩
  | add rd x y => exact ⟨a, b, c⟩
  | lfence => exact ⟨a, b, c⟩

theorem ustep_dc (i : UInsn) {s : MSt} {v : Tn} (hI : Inv C s) (hc : s.cr3 = C.cr3 v)
    (a : Nat) (ha : C.own a ≠ v) : (ustep i s).1.dc (cset a) = s.dc (cset a) := by
  cases i <;> exact ustep0_dc C _ hI hc a ha

/-- Another tenant's step leaves `u`'s view unchanged. -/
theorem ustep_other (i : UInsn) {s : MSt} {u v : Tn} (hI : Inv C s) (hc : s.cr3 = C.cr3 v)
    (hne : v ≠ u) : Lo C u (ustep i s).1 s := by
  obtain ⟨-, h2, h3⟩ := ustep_inv C i hI hc
  have hq : P C u ≠ P C v := fun h => hne (C.pcid_inj u v h).symm
  exact ⟨fun a ha => h2 a (by rw [ha]; exact Ne.symm hne), (h3 _ hq).1, (h3 _ hq).2,
    fun a ha => ustep_dc C i hI hc a (by rw [ha]; exact Ne.symm hne)⟩

/-- The running tenant's step on the bounded caches depends only on its view and its
context: equal costs, registers and views afterwards (evictions included). -/
theorem ustep_congr (i : UInsn) {s1 s2 : MSt} {u : Tn} (hI1 : Inv C s1) (hI2 : Inv C s2)
    (hc1 : s1.cr3 = C.cr3 u) (hc2 : s2.cr3 = C.cr3 u) (hr : s1.reg = s2.reg)
    (hal : allowed s1 = allowed s2) (hL : Lo C u s1 s2) :
    (ustep i s1).2 = (ustep i s2).2 ∧ (ustep i s1).1.reg = (ustep i s2).1.reg ∧
    Lo C u (ustep i s1).1 (ustep i s2).1 := by
  obtain ⟨e1, e2, e3⟩ := ustep0_congr C i hI1 hI2 hc1 hc2 hr hal hL
  have p1 := pcid_of C hc1
  have p2 := pcid_of C hc2
  have ev : ∀ va, Lo C u (evict (pcid s1) va (ustep0 i s1).1) (evict (pcid s2) va (ustep0 i s2).1) :=
    fun va => by
      rw [p1, p2]
      obtain ⟨t, q⟩ := evict_congr (P C u) va (P C u) _ _ e3.2.1 e3.2.2.1
      exact ⟨e3.1, t, q, e3.2.2.2⟩
  cases i with
  | ld rd ra => exact ⟨e1, e2, by have := ev (s1.reg ra); simp only [ustep]; rw [← hr]; exact this⟩
  | st ra rs => exact ⟨e1, e2, by have := ev (s1.reg ra); simp only [ustep]; rw [← hr]; exact this⟩
  | mov rd x => exact ⟨e1, e2, e3⟩
  | add rd x y => exact ⟨e1, e2, e3⟩
  | lfence => exact ⟨e1, e2, e3⟩

/-! ## Scheduling and noninterference -/

/-- World switch to `u` without a TLB flush: load `u`'s CR3 (PCID and table root), its
saved registers, CPL 3 and its PKRU. The TLB and paging-structure caches are kept. -/
def switch (u : Tn) (S : MSt × (Tn → Nat → Nat)) : MSt :=
  { S.1 with cr3 := C.cr3 u, reg := S.2 u, cpl := 3, pkru := C.pk u }

variable [DecidableEq Tn]

/-- Run a schedule: each entry switches to its tenant and runs one user instruction;
the tenant's registers are saved afterwards. Returns the final machine and saved
registers, and each entry's tenant and full x86 cost. -/
def run : List (Tn × UInsn) → MSt × (Tn → Nat → Nat) →
    (MSt × (Tn → Nat → Nat)) × List (Tn × Cost Res)
  | [], S => (S, [])
  | (u, i) :: σ, S =>
    let r := ustep i (switch C u S)
    let R := run σ (r.1, fun w => if w = u then r.1.reg else S.2 w)
    (R.1, (u, r.2) :: R.2)

theorem run_rel (u : Tn) : ∀ (σ : List (Tn × UInsn)) (S1 S2 : MSt × (Tn → Nat → Nat)),
    Inv C S1.1 → Inv C S2.1 → Lo C u S1.1 S2.1 → S1.2 u = S2.2 u →
    S1.1.smap = S2.1.smap → S1.1.ac = S2.1.ac →
    (run C σ S1).2.filter (fun p => decide (p.1 = u)) =
      (run C (σ.filter (fun p => decide (p.1 = u))) S2).2 ∧
    (run C σ S1).1.2 u = (run C (σ.filter (fun p => decide (p.1 = u))) S2).1.2 u := by
  intro σ
  induction σ with
  | nil => intro S1 S2 _ _ _ hr _ _; exact ⟨rfl, hr⟩
  | cons p σ ih =>
    intro S1 S2 hI1 hI2 hL hr hsm hac
    obtain ⟨v, i⟩ := p
    obtain ⟨i1, -, -⟩ := ustep_inv C i (s := switch C v S1) hI1 rfl
    obtain ⟨c1, -, -, c4, c5⟩ := ustep_ctx i (switch C v S1)
    by_cases hv : v = u
    · subst hv
      obtain ⟨i2, -, -⟩ := ustep_inv C i (s := switch C v S2) hI2 rfl
      obtain ⟨d1, -, -, d4, d5⟩ := ustep_ctx i (switch C v S2)
      have hal : allowed (switch C v S1) = allowed (switch C v S2) :=
        allowed_congr rfl hsm hac rfl
      obtain ⟨e1, e2, e3⟩ := ustep_congr C i (s1 := switch C v S1) (s2 := switch C v S2)
        hI1 hI2 rfl rfl hr hal hL
      simp only [run, List.filter_cons, decide_true, if_true]
      obtain ⟨h1, h2⟩ := ih ((ustep i (switch C v S1)).1,
          fun w => if w = v then (ustep i (switch C v S1)).1.reg else S1.2 w)
        ((ustep i (switch C v S2)).1,
          fun w => if w = v then (ustep i (switch C v S2)).1.reg else S2.2 w)
        i1 i2 e3 (by simp [e2]) (c4.trans (hsm.trans d4.symm)) (c5.trans (hac.trans d5.symm))
      exact ⟨by rw [h1, e1], h2⟩
    · have hL' : Lo C u (ustep i (switch C v S1)).1 S2.1 :=
        (ustep_other C i (s := switch C v S1) hI1 rfl hv).trans _ hL
      simp only [run, List.filter_cons, hv, decide_false, Bool.false_eq_true, if_false]
      exact ih ((ustep i (switch C v S1)).1,
          fun w => if w = v then (ustep i (switch C v S1)).1.reg else S1.2 w) S2
        i1 hI2 hL' (by simp [Ne.symm hv, hr]) (c4.trans hsm) (c5.trans hac)

/-- **Noninterference on x86 with PCID-tagged TLBs and paging-structure caches, timing
included.** Under any schedule, tenant `u`'s per-instruction x86 costs (instructions,
lines, loads, page-table writes, walks, fences, …) and its final registers are exactly
those of the schedule with every other tenant's instructions removed. World switches do
not flush the TLB or the paging-structure caches. -/
theorem x86_ni (σ : List (Tn × UInsn)) (S : MSt × (Tn → Nat → Nat)) (hI : Inv C S.1) (u : Tn) :
    (run C σ S).2.filter (fun p => decide (p.1 = u)) =
      (run C (σ.filter (fun p => decide (p.1 = u))) S).2 ∧
    (run C σ S).1.2 u = (run C (σ.filter (fun p => decide (p.1 = u))) S).1.2 u :=
  run_rel C u σ S S hI hI (Lo.refl C u S.1) rfl rfl rfl

/-! ## Global leaves break isolation -/

/-- Tenant B's tables (root 8192): a 4-level path for virtual page 0 ending in a
**global** user leaf for frame 24576. Tenant A's root (4096) maps nothing. -/
def memG (a : Nat) : Nat :=
  if a = 8192 then 12288 + 7 else if a = 12288 then 16384 + 7 else
  if a = 16384 then 20480 + 7 else if a = 20480 then 24576 + 7 + 256 else 0

def sG : MSt :=
  { reg := fun _ => 0, mem := memG, cr3 := 0, tlb := fun _ _ => none, btb := fun _ => none, specCtrl := 0, cpl := 3 }

/-- **A global leaf leaks across PCIDs.** B (PCID 2) loads from virtual address 0, which
fills a `GTAG` TLB entry. A (PCID 1) then loads from address 0: it hits with no walk and
reads B's frame, while alone it walks once and faults. So `Good`'s no-global-leaf
condition is needed. -/
theorem global_leaks :
    let s1 := (ustep (.ld 0 1) { sG with cr3 := 8192 + 2 }).1
    (ustep (.ld 0 1) { s1 with cr3 := 4096 + 1 }).2.get .walk = 0 ∧
    (ustep (.ld 0 1) { s1 with cr3 := 4096 + 1 }).2.get .load = 1 ∧
    (ustep (.ld 0 1) { sG with cr3 := 4096 + 1 }).2.get .walk = 1 ∧
    (ustep (.ld 0 1) { sG with cr3 := 4096 + 1 }).2.get .load = 0 := by
  decide

end FormLang.X86.Ni
