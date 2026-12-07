import Std

/-! Target facts for the inventoried XPS, not a complete Intel ISA semantics.
Linux logical CPU numbers are host observations, not Intel architectural IDs.
A missing reported cache is not evidence of physical absence. -/
namespace FormLang.Hardware.Xps388H

abbrev Cpu := Fin 16
structure Cache where
  level : Nat
  kind : String
  kib : Nat
  lineBytes : Nat
  shared : List Nat
  deriving DecidableEq, Repr

def reportedCaches (cpu : Cpu) : List Cache := Id.run do
  let n := cpu.val
  let l2Group := if n < 4 then [n] else (List.range 4).map (4*(n/4) + ·)
  return [⟨1,"Data",if n < 4 then 48 else 32,64,[n]⟩,
          ⟨1,"Instruction",64,64,[n]⟩,
          ⟨2,"Unified",if n < 4 then 3072 else 4096,64,l2Group⟩] ++
    (if n < 12 then [⟨3,"Unified",18432,64,List.range 12⟩] else [])

/-- Selected supported features only. Omission does not imply unsupported. -/
def requiredFlags := ["sse2", "avx", "avx2"]
inductive Encoding | sse2 | avx2 deriving DecidableEq

def packedAddQBits : Encoding → Nat | .sse2 => 128 | .avx2 => 256

theorem lanes : packedAddQBits .sse2 / 64 = 2 ∧ packedAddQBits .avx2 / 64 = 4 := by decide

/-- Cache residency at entry and execution timing are unconstrained. This is
an overapproximation, not a predictor; a task contract may refine it. -/
structure World where
  residentL1 : Cpu → Nat → Bool -- logical CPU and cache-line number
  cycles : Cpu → List UInt8 → Nat

def Guaranteed (p : World → Prop) := ∀ w, p w

theorem residency_unknown (c : Cpu) (line : Nat) :
    ¬ Guaranteed (fun w => w.residentL1 c line = true) ∧
    ¬ Guaranteed (fun w => w.residentL1 c line = false) := by
  constructor
  · intro h; exact Bool.noConfusion (h ⟨fun _ _ => false, fun _ _ => 0⟩)
  · intro h; exact Bool.noConfusion (h ⟨fun _ _ => true, fun _ _ => 0⟩)

/-- Distinct lines in a contiguous nonwrapping mathematical byte range. -/
def footprint (start bytes : Nat) := if bytes = 0 then 0 else (start+bytes-1)/64 - start/64 + 1

theorem pageFootprint (k : Nat) : footprint (64*k) 4096 = 64 := by unfold footprint; simp; omega

/-- Reference specification by individual byte address, independent of the
closed-form footprint. Addresses belong to one nonwrapping address space. -/
def touches (start size line : Nat) : Prop :=
  ∃ address, start ≤ address ∧ address < start + size ∧ address / 64 = line

/-- Exact in both directions, for every offset and size including empty ranges. -/
theorem footprint_exact (start size line : Nat) :
    touches start size line ↔ start / 64 ≤ line ∧ line < start / 64 + footprint start size := by
  unfold touches footprint
  split <;> rename_i h
  · subst size; simp; omega
  · constructor
    · rintro ⟨a, ha, hb, rfl⟩; omega
    · intro bounds
      by_cases inside : start ≤ 64 * line
      · exact ⟨64 * line, inside, by omega, by omega⟩
      · exact ⟨start, Nat.le_refl _, by omega, by omega⟩

/-- Safe query: a wrapping 64-bit interval has no result in this scope. -/
def footprint64 (start : UInt64) (size : Nat) : Option Nat :=
  if start.toNat + size ≤ 2^64 then some (footprint start.toNat size) else none

example : footprint64 63 2 = some 2 := by decide
example : footprint64 0xffffffffffffffff 1 = some 1 := by decide
example : footprint64 0xffffffffffffffff 2 = none := by decide
example : footprint64 63 0 = some 0 := by decide

end FormLang.Hardware.Xps388H
