import FormLang.Sys.Core

/-!
# Data layout

Memory is word addressed. A `Layout` lists fields and their sizes in words.
Offsets are computed **at compile time**: `field L p f` emits `p + offset`
(two instructions), and nothing at all for offset 0. `offset_size_le` is the
in-bounds theorem: every declared field lies inside the struct.
-/

namespace FormLang.Sys
open Isa

structure Layout where
  fields : List (String × Nat)

namespace Layout

def sizeL : List (String × Nat) → Nat
  | [] => 0
  | (_, s) :: r => s + sizeL r

def offsetL : List (String × Nat) → String → Nat
  | [], _ => 0
  | (n, s) :: r, f => if n = f then 0 else s + offsetL r f

def fsizeL : List (String × Nat) → String → Nat
  | [], _ => 0
  | (n, s) :: r, f => if n = f then s else fsizeL r f

def size (L : Layout) : Nat := sizeL L.fields
def offset (L : Layout) (f : String) : Nat := offsetL L.fields f
def fsize (L : Layout) (f : String) : Nat := fsizeL L.fields f
def has (L : Layout) (f : String) : Prop := f ∈ L.fields.map (·.1)

theorem offsetL_le : ∀ (fs : List (String × Nat)) (f : String), f ∈ fs.map (·.1) →
    offsetL fs f + fsizeL fs f ≤ sizeL fs
  | [], _, h => by simp at h
  | (n, s) :: r, f, h => by
    simp only [offsetL, fsizeL, sizeL]
    split
    · omega
    · have : f ∈ r.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm ‹_›
        · exact h
      have := offsetL_le r f this; omega

/-- **In bounds**: a declared field `[offset, offset + fsize)` lies inside the struct. -/
theorem offset_size_le (L : Layout) {f : String} (h : L.has f) : L.offset f + L.fsize f ≤ L.size :=
  offsetL_le _ _ h

end Layout

/-- Address of field `f` of the struct at `p`. Offset 0 costs nothing. -/
def field (L : Layout) (p : Exp) (f : String) : Sys Exp :=
  if L.offset f = 0 then pure p else do let o ← imm (L.offset f); add p o

scoped notation:max p "->[" L "]" f => field L p f

end FormLang.Sys
