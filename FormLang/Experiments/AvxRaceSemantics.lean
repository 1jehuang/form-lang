import FormLang.Experiments.AvxRaceEmitter
import FormLang.Surface
import FormLang.Tactics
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

/-- A logical input cursor for streaming composition, not a claim that the
    machine leaf modifies RDI. Exact cost counts operand words, not cycles,
    cache traffic, instructions, or an unrestricted lower bound for summation. -/
structure Stream where
  mem : Nat → UInt64
  pos : Nat
  acc : UInt64

inductive Op where | clear | one | leaf

def reads := loads.length * 4

set_option maxRecDepth 8192 in
theorem reads_eq : reads = 512 := by decide +kernel

def step : Op → Stream → Stream × Cost Unit
  | .clear, s => ({s with acc := 0}, 0)
  | .one, s => ({s with pos := s.pos+1, acc := s.acc + s.mem s.pos}, ⟨fun _ => 1⟩)
  | .leaf, s => ({s with pos := s.pos+reads, acc := result.eval (fun i => s.mem (s.pos+i))},
                 ⟨fun _ => reads⟩)

def iface : Iface Unit := ⟨Op, Stream, step⟩
def spec (s t : Stream) := t = ⟨s.mem, s.pos+512,
  (List.range 512).foldl (fun a i => a + s.mem (s.pos+i)) 0⟩
def charge (_ : Stream) : Cost Unit := ⟨fun _ => 512⟩

private theorem cursor (o : Op) (s : Stream) :
    (step o s).1.pos ≤ s.pos + (step o s).2.get () := by
  cases o <;> exact Nat.le_refl _

/-- Full evidence against all programs over `iface`, for `spec` including
    input consumption. The scalar clear/read operations are available too. -/
def strict : Fn iface .full where
  body := .op .leaf
  spec := spec
  costFn := charge
  lowerBound := charge
  spec_ok s := by simp [spec, post, iface, exec, step, reads_eq, equals_scalar]
  cost_exact s := by simp [cost, iface, exec, step, reads_eq, charge]
  lb_valid Q h s _ := by
    have hp := potential_bound step Stream.pos () cursor Q s
    change (post iface Q s).pos ≤ s.pos + (cost iface Q s).get () at hp
    rw [show post iface Q s = _ from h s] at hp
    exact Nat.le_of_add_le_add_left hp
  certificate := fun _ _ => rfl

end FormLang.AvxRaceSemantics
