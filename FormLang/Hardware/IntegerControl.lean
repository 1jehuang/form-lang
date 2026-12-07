import Std

/-! Intel SDM Vol. 2 ADD, Jcc: 64-bit ADD and the CF/ZF/SF/OF projection
used by unsigned/signed comparisons. PF/AF, addressing, faults and fetch are
not modeled here. Branch target selection assumes validated candidate RIPs. -/
namespace FormLang.Hardware.IntegerControl

structure Flags where
  cf : Bool
  zf : Bool
  sf : Bool
  of_ : Bool
  deriving DecidableEq, Repr

def sign (x : UInt64) : Bool := x.toNat ≥ 2^63

def add64 (x y : UInt64) : UInt64 × Flags :=
  let v := x+y
  (v, ⟨x.toNat+y.toNat ≥ 2^64, v == 0, sign v, sign x == sign y && sign v != sign x⟩)

inductive Cond | zero | below | less | above | greater deriving DecidableEq

def taken (f : Flags) : Cond → Bool
  | .zero => f.zf
  | .below => f.cf
  | .less => f.sf != f.of_
  | .above => !f.cf && !f.zf
  | .greater => !f.zf && f.sf == f.of_

def nextRip (f : Flags) (c : Cond) (fallthrough target : UInt64) :=
  if taken f c then target else fallthrough

theorem branch_targets (f : Flags) (c : Cond) (pc dst : UInt64) :
    nextRip f c pc dst = pc ∨ nextRip f c pc dst = dst := by
  unfold nextRip; split <;> simp_all

example : add64 0xffffffffffffffff 1 = (0,⟨true,true,false,false⟩) := by decide
example : add64 0x7fffffffffffffff 1 = (0x8000000000000000,⟨false,false,true,true⟩) := by decide
example : nextRip (add64 0x7fffffffffffffff 1).2 .less 8 16 = 8 := by decide
end FormLang.Hardware.IntegerControl
