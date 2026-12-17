import FormLang.Stage2.ModuleGuestOutput

/-! Register and memory invariants of the logic expansion. The dependency
loop may clobber the name scanner's scratch registers, but not the current
node or the span of the theorem being proved. -/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure Fixed (s t : St) : Prop where
  mode : t.regs R.mode = s.regs R.mode
  stop : t.regs R.stop = s.regs R.stop
  names : t.regs R.names = s.regs R.names
  terms : t.regs R.terms = s.regs R.terms
  heap : t.regs R.heap = s.regs R.heap
  name : t.regs R.name = s.regs R.name
  target : t.regs R.target = s.regs R.target
  split : t.regs R.split = s.regs R.split

variable {s t u : St} {xs ys : Cells}

theorem Fixed.trans (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  ⟨b.mode.trans a.mode,b.stop.trans a.stop,b.names.trans a.names,b.terms.trans a.terms,
    b.heap.trans a.heap,b.name.trans a.name,b.target.trans a.target,b.split.trans a.split⟩

structure Emit (s t : St) (xs : Cells) : Prop where
  fixed : Fixed s t
  wrote : Wrote s t (s.regs R.out) xs
  out : t.regs R.out = s.regs R.out + xs.length

namespace Emit

theorem of_output (o : Output s t xs) : Emit s t xs := by
  refine ⟨?_,o.wrote,o.out⟩
  constructor <;> exact o.regs _ (by decide) (by decide)

theorem append (a : Emit s t xs) (b : Emit t u ys) : Emit s u (xs ++ ys) :=
  ⟨a.fixed.trans b.fixed,a.wrote.append b.wrote a.out,
    by rw [b.out,a.out,List.length_append,Nat.add_assoc]⟩

theorem table (o : Emit s t xs) (lo : 1048576 ≤ s.regs R.out) (hi : t.regs R.out ≤ 2097152) :
    TableFrame s t := o.wrote.table o.fixed.heap (by omega) (by rw [←o.out]; omega)

theorem keep (o : Emit s t xs) {a : Nat} (data : At s.mem a ys) (lo : 8500000 ≤ a)
    (hi : t.regs R.out ≤ 2097152) : At t.mem a ys :=
  o.wrote.keep data (.inr (by rw [←o.out]; omega))

end Emit

/-- The implication suffix and `intro;` are bursts of stores with constant
address offsets. No register advances until the whole burst is written. -/
def burst (s : St) (a : Nat) : Cells → St
  | [] => s
  | x :: xs => burst (store s a x) (a + 1) xs

theorem wrote_burst (s : St) (a : Nat) (xs : Cells) : Wrote s (burst s a xs) a xs := by
  induction xs generalizing s a with
  | nil => exact Wrote.nil rfl
  | cons x xs ih =>
    have one : Wrote s (store s a x) a [x] := Wrote.one rfl
    exact one.cons (ih _ _) rfl

abbrev intros (gs : List Cells) := gs.flatMap (fun _ => ascii "intro;")

abbrev body (p : Logic) (gs : List Cells) := p.goal ++ 10 :: p.script gs

theorem payload_eq (p : Logic) (gs : List Cells) :
    p.payload gs = gs.flatMap premise ++ body p gs := List.append_assoc _ _ _

theorem intros_length (gs : List Cells) : (intros gs).length = gs.length * 6 := by
  induction gs with
  | nil => rfl
  | cons x gs ih =>
    unfold intros at ih ⊢
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 6 + gs.length * 6 = _
    omega

theorem body_length (p : Logic) (gs : List Cells) :
    (body p gs).length = p.goal.length + 1 + gs.length * 6 + p.tactics.length := by
  unfold body Logic.script
  rw [List.length_append,List.length_cons,List.length_append,intros_length]
  omega

end FormLang.Stage2.ModuleGuest.Expansion
