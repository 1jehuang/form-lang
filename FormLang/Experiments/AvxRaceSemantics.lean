import FormLang.Experiments.AvxRaceEmitter
import Std

namespace FormLang.AvxRaceSemantics
open AvxRaceEmitter

/- Symbolic semantics for the emitted fixed-size leaf. Word addresses are
   relative to RDI. The calling convention, readable memory, assembly/encoding
   and the processor's implementation of each instruction remain assumptions. -/
inductive Expr where
  | zero | word (i : Nat) | add (x y : Expr)

def Expr.indices : Expr → List Nat
  | .zero => [] | .word i => [i] | .add a b => a.indices ++ b.indices

def Expr.eval (mem : Nat → UInt64) : Expr → UInt64
  | .zero => 0 | .word i => mem i | .add a b => a.eval mem + b.eval mem

abbrev Regs := Nat → Nat → Expr

def loadStep (s : Regs) (l : Load) : Regs := fun r j =>
  if r = l.chunk.val % 8 then
    let w := Expr.word (l.byteOffset / 8 + j)
    if l.chunk.val < 8 then w else .add (s r j) w
  else s r j

def pairs := ([4,2,1] : List Nat).flatMap fun d => (List.range d).map fun i => (i,i+d)

theorem reduction_render : pairs.map (fun (i,k) => s!"vpaddq ymm{i}, ymm{i}, ymm{k}") = reduction := by decide +kernel

def reduceStep (s : Regs) (p : Nat × Nat) : Regs := fun r j =>
  if r = p.1 then .add (s r j) (s p.2 j) else s r j

/-- The low half is added to the extracted high half, then a shift by eight
    bytes moves the other low-half lane into position for the final add. -/
def result : Expr :=
  let s := loads.foldl loadStep (fun _ _ => .zero)
  let v := pairs.foldl reduceStep s 0
  .add (.add (v 0) (v 2)) (.add (v 1) (v 3))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem permutes : result.indices.Perm (List.range 512) := by
  decide +kernel

private theorem eval_acc (e : Expr) (m : Nat → UInt64) (a : UInt64) :
    e.indices.foldl (fun t i => t + m i) a = a + e.eval m := by
  induction e generalizing a with
  | zero => simp [Expr.indices, Expr.eval]
  | word => rfl
  | add x y hx hy => simp [Expr.indices, Expr.eval, List.foldl_append, hx, hy, UInt64.add_assoc]

private theorem perm_acc (m : Nat → UInt64) {xs ys : List Nat} (h : xs.Perm ys) (a : UInt64) :
    xs.foldl (fun t i => t + m i) a = ys.foldl (fun t i => t + m i) a := by
  induction h generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y l => simp only [List.foldl_cons, UInt64.add_assoc]; rw [UInt64.add_comm (m x) (m y)]
  | trans _ _ ih₁ ih₂ => exact (ih₁ a).trans (ih₂ a)

/-- Equality of actual wrapping values, without any assumptions on their size. -/
theorem equals_scalar (m : Nat → UInt64) :
    result.eval m = (List.range 512).foldl (fun t i => t + m i) 0 := by
  simpa only [eval_acc, UInt64.zero_add] using perm_acc m permutes 0

end FormLang.AvxRaceSemantics
