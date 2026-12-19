import FormLang.Machine.Session

/-! Fresh four-level 4 KiB user-write translation in a coherent direct-map
snapshot. No interfering TLB or paging-structure cache state, concurrent
mutation, or additional protection checks. Other reserved bits are assumed
valid. This computes an address only, not accessed/dirty side effects. -/
namespace FormLang.Machine.UserWalk
open Proc

def direct (pa : Word) : Word := 0xffff800000000000 + pa

theorem direct_toNat {pa : Word} (h : pa.toNat < 0xc0000000) :
    (direct pa).toNat = 0xffff800000000000 + pa.toNat := by
  rw [direct, UInt64.toNat_add, Nat.mod_eq_of_lt]
  · rfl
  · change 0xffff800000000000 + pa.toNat < 18446744073709551616
    omega

/-- Bits 51:12, with twelve low zeros. -/
def frame (e : Word) := (e.toNat / 4096 % 2^40) * 4096

def slot (va parent : Word) (shift : Nat) :=
  direct (UInt64.ofNat (frame parent + va.toNat / 2^shift % 512 * 8))

def entry (m : RAM) (va parent : Word) (shift : Nat) :=
  readLE m (slot va parent shift) 8

def step (m : RAM) (va parent : Word) (shift : Nat) : Option Word :=
  if frame parent < 0xc0000000 then
    let e := entry m va parent shift
    if e &&& 7 = 7 ∧ (shift = 12 ∨ e &&& 128 = 0) then some e else none
  else none

def address (va e : Word) := UInt64.ofNat (frame e + va.toNat % 4096)

def walk (m : RAM) (cr3 va : Word) : Option Word := do
  if 0x400000 ≤ va.toNat ∧ va.toNat < 2^47 then
    let a ← step m va cr3 39
    let b ← step m va a 30
    let c ← step m va b 21
    let d ← step m va c 12
    if 0x400000 ≤ frame d ∧ frame d < 0xc0000000 then some (address va d) else none
  else none

def Edge (m : RAM) (va parent : Word) (shift : Nat) (e : Word) : Prop :=
  frame parent < 0xc0000000 ∧ entry m va parent shift = e ∧
  e &&& 7 = 7 ∧ (shift = 12 ∨ e &&& 128 = 0)

def Path (m : RAM) (cr3 va pa : Word) : Prop :=
  (0x400000 ≤ va.toNat ∧ va.toNat < 2^47) ∧
  ∃ a, Edge m va cr3 39 a ∧ ∃ b, Edge m va a 30 b ∧
  ∃ c, Edge m va b 21 c ∧ ∃ d, Edge m va c 12 d ∧
  (0x400000 ≤ frame d ∧ frame d < 0xc0000000) ∧ address va d = pa

variable {m n : RAM} {cr3 va pa : Word}

theorem step_iff {p e : Word} {s : Nat} : step m va p s = some e ↔ Edge m va p s e := by
  unfold step Edge
  by_cases h : entry m va p s = e
  · simp [h] <;> grind
  · simp [h]

theorem walk_iff : walk m cr3 va = some pa ↔ Path m cr3 va pa := by
  simp [walk, Path, Option.bind_eq_some_iff, step_iff]

theorem bounds (h : walk m cr3 va = some pa) :
    0x400000 ≤ pa.toNat ∧ pa.toNat < 0xc0000000 ∧ pa.toNat % 4096 = va.toNat % 4096 := by
  obtain ⟨_, _, _, _, _, _, _, d, _, ⟨lo, hi⟩, rfl⟩ := walk_iff.mp h
  have eq : (address va d).toNat = frame d + va.toNat % 4096 := by
    change (frame d + va.toNat % 4096) % 18446744073709551616 = _
    apply Nat.mod_eq_of_lt
    change frame d + va.toNat % 4096 < 18446744073709551616
    omega
  rw [eq]
  unfold frame at *
  omega

/-- Agreement only on the four reached little-endian words. -/
theorem stable (h : walk m cr3 va = some pa)
    (same : ∀ a b c, Edge m va cr3 39 a → Edge m va a 30 b → Edge m va b 21 c →
      entry n va cr3 39 = entry m va cr3 39 ∧ entry n va a 30 = entry m va a 30 ∧
      entry n va b 21 = entry m va b 21 ∧ entry n va c 12 = entry m va c 12) :
    walk n cr3 va = some pa := by
  obtain ⟨v,a,A,b,B,c,C,d,D,t⟩ := walk_iff.mp h
  obtain ⟨i,j,k,l⟩ := same a b c A B C
  apply walk_iff.mpr
  refine ⟨v,a,?_,b,?_,c,?_,d,?_,t⟩
  · simpa only [Edge,i] using A
  · simpa only [Edge,j] using B
  · simpa only [Edge,k] using C
  · simpa only [Edge,l] using D

end FormLang.Machine.UserWalk
