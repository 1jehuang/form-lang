import FormLang.Machine.Session

/-! Constant-size tests for modular access ranges. In particular, do not
    enumerate a 64-bit REP count, or truncate 8*count to a machine word. -/
namespace FormLang.Machine.Window
open Proc

def disjoint (p : Word) (n l h : Nat) :=
  decide (h ≤ l ∨ n ≤ (if p.toNat < l then l - p.toNat else if p.toNat < h then 0
    else 2^64 - p.toNat + l))

theorem exact_range {p : Word} {n l h : Nat} (size : h ≤ 2^64) :
    disjoint p n l h = true ↔
      ∀ a : Word, l ≤ a.toNat → a.toNat < h → PhysicalFetch.away p n a := by
  simp only [disjoint,decide_eq_true_eq]
  constructor
  · intro sep a low high j small eq
    subst a
    have bound := p.toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod] at low high
    split at sep
    · omega
    · split at sep <;> omega
  · intro all
    by_cases empty : h ≤ l
    · exact .inl empty
    right
    have a := p.toNat_lt
    have back : (UInt64.ofNat l).toNat = l := by rw [UInt64.toNat_ofNat']; omega
    have conflict := all (UInt64.ofNat l) (by omega) (by omega)
    split
    · next b =>
        refine Nat.le_of_not_lt fun hi => ?_
        apply conflict (l - p.toNat) (by omega)
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add,UInt64.toNat_ofNat',Nat.add_mod_mod,back]
        omega
    · split
      · next b =>
          refine Nat.le_of_not_lt fun hi => ?_
          exact all p (by omega) b 0 (by omega) (by simp)
      · refine Nat.le_of_not_lt fun hi => ?_
        apply conflict (2^64 - p.toNat + l) (by omega)
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add,UInt64.toNat_ofNat',Nat.add_mod_mod,back]
        omega

def excludes (p : Word) (n lo hi : Nat) : Bool := disjoint p n lo (min hi (2^64))

theorem excludes_iff {p n l h} : excludes p n l h = true ↔
    ∀ a : Word, l ≤ a.toNat → a.toNat < h → PhysicalFetch.away p n a := by
  rw [excludes, exact_range (Nat.min_le_right _ _)]
  simp only [Nat.lt_min,UInt64.toNat_lt,and_true]

def area (f : File) (lo hi : Nat) (a : Word) :=
  ((lo ≤ a.toNat ∧ a.toNat < hi) ∨ (0x100000 ≤ a.toNat ∧ a.toNat < (text f).limit)) ∨ Guard.desc a

def clear (f : File) (lo hi : Nat) (p : Word) (n : Nat) :=
  excludes p n lo hi && excludes p n 0x100000 (text f).limit &&
    excludes p n 0x122000 0x122040 && excludes p n 0x123000 0x123280

theorem clear_iff {f lo hi p n} : clear f lo hi p n = true ↔
    ∀ a, area f lo hi a → PhysicalFetch.away p n a := by
  simp only [clear, Bool.and_eq_true,excludes_iff]
  constructor
  · rintro ⟨⟨⟨l,t⟩,g⟩,d⟩ a (((⟨x,y⟩|⟨x,y⟩))|(⟨x,y⟩|⟨x,y⟩))
    · exact l a x y
    · exact t a x y
    · exact g a x y
    · exact d a x y
  · intro keep
    exact ⟨⟨⟨fun a x y => keep a (.inl (.inl ⟨x,y⟩)), fun a x y => keep a (.inl (.inr ⟨x,y⟩))⟩,
      fun a x y => keep a (.inr (.inl ⟨x,y⟩))⟩,fun a x y => keep a (.inr (.inr ⟨x,y⟩))⟩

theorem rep {p : Word} {a : Word} {w n : Nat} : RawMemory.Outside p w 0 n a ↔
    PhysicalFetch.away p (w*n) a := by
  constructor
  · intro away j hj
    have hw : 0 < w := Nat.pos_of_mul_pos_right (by omega : 0 < w*n)
    have step := away (j/w) (Nat.zero_le _) (by rw [Nat.zero_add]; exact (Nat.div_lt_iff_lt_mul hw).mpr (Nat.mul_comm n w ▸ hj))
      (j%w) (Nat.mod_lt j hw)
    rwa [RawMemory.addr,UInt64.add_assoc,← UInt64.ofNat_add,Nat.div_add_mod] at step
  · intro away k _ hk u hu
    rw [RawMemory.addr,UInt64.add_assoc,← UInt64.ofNat_add]
    apply away
    have step := Nat.mul_le_mul_left w (show k+1 ≤ n by omega)
    rw [Nat.mul_succ] at step
    omega

end FormLang.Machine.Window
