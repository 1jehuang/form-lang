import FormLang.Machine.ObjectAudit

/-! Invariants at the three boundaries of scalar register allocation. A plan
partitions physical registers into the pinned and still vacant ones; the
second pass consumes the latter or selects the full-frame implementation. -/
namespace FormLang.Machine.ObjectPlan
open Obj ObjectMap Isa

structure Pool (ss : List (Nat × Nat)) (r : Nat) : Prop where
  ids : (ss.map Prod.fst).Nodup
  regs : (ss.map Prod.snd).Nodup
  bounds : ∀ i x, (i,x) ∈ ss → i < 27 ∧ x ≤ 12 ∧ x ≠ 4
  args : ∀ i, i < 6 → (i, arg i) ∈ ss
  rax : (r,0) ∈ ss

structure Holds (a : Array Nat) (is free : List Nat) : Prop where
  size : a.size = 27
  valid : Valid (lookup a)
  left : ∀ i, i ∈ is → 6 ≤ i ∧ i < 27 ∧ lookup a i = 16
  ids : is.Nodup
  regs : free.Nodup
  avail : ∀ x, x ∈ free → x ≤ 12 ∧ x ≠ 4 ∧ ∀ i, used (lookup a) i → lookup a i ≠ x

structure Pins (v : Array Bool) (ss : List (Nat × Nat)) : Prop where
  holds : Holds (pin v ss) (pending v (pin v ss)) (vacant v ss)
  visible : ∀ i, i < 27 → v[i]?.getD false = true →
    used (lookup (pin v ss)) i ∨ i ∈ pending v (pin v ss)
  fixed : ∀ i x, (i,x) ∈ ss → v[i]?.getD false = true →
    used (lookup (pin v ss)) i ∧ lookup (pin v ss) i = x

structure Filled (a : Array Nat) (is : List Nat) (h : Homes) : Prop where
  valid : Valid h
  visible : ∀ i, used (lookup a) i ∨ i ∈ is → used h i
  fixed : ∀ i, used (lookup a) i → h i = lookup a i

def reads : Instr → List Nat
  | .basic b => operands b
  | .bz i _ => [i]
  | .jmp _ => []

def Mentioned (C : List Instr) (i : Nat) := ∃ row ∈ C, i ∈ reads row

end FormLang.Machine.ObjectPlan
