import FormLang.Stage2.NamedVectorParse
import FormLang.Stage2.NamedControlImage
import FormLang.Simd.VectorPlanRow

/-!
# Operand setup and four-cell vector records

Modes 5 and 6 and the vector-store exit from mode 1 never redirect the
last scalar write into a named destination. A direct literal transfer is
checked statically. Other addresses are checked by the generated native
transfer at run time, not by this assembler. No dynamic RAM access or
finite-word arithmetic assumption is made here.
-/
namespace FormLang.Stage2.NamedVector
open NamedScalar
open Simd (Bin Lane Ram)
open Simd.Relocation (Plan Row reserve)

variable {n m : Nat}

/-- `transfer`: exactly the guest's two forbidden ranges for a literal. -/
def literalOK (v : Nat) : Bool :=
  if v > 16777212 then false else if v < 4093 then true else decide (4608 ≤ v)

theorem literalOK_iff (v : Nat) : literalOK v = true ↔ ∀ i : Lane, Ram (v + i.val) := by
  have span : literalOK v = true ↔ v ≤ 16777212 ∧ (v < 4093 ∨ 4608 ≤ v) := by
    unfold literalOK; split <;> simp <;> omega
  rw [span]
  constructor
  · intro h i; unfold Ram; omega
  · intro h
    have lo : Ram v := h 0
    have hi : Ram (v+3) := h 3
    unfold Ram at lo hi; omega

def checkAddress : Expr n true → Bool
  | .lit v => literalOK v.val
  | _ => true

/-- `p == start + 3` and `[start] == 1` mean a whole address consisting
of exactly one literal token, not a literal prefix of a larger expression. -/
theorem checkAddress_iff (ns : NamedParse.Names) (e : Expr ns.length true) :
    checkAddress e = true ↔ ∀ v, NamedParse.expression ns e = [.lit v] → ∀ i : Lane, Ram (v + i.val) := by
  cases e with
  | bin a op b =>
    have pos : 0 < (NamedParse.expression ns b).length := by
      cases b <;> simp [NamedParse.expression]
    refine ⟨fun _ v eq => ?_, fun _ => rfl⟩
    have len := congrArg List.length eq
    simp only [NamedParse.expression, List.length_append, List.length_cons, List.length_nil] at len
    omega
  | _ => simp [checkAddress, NamedParse.expression, literalOK_iff]

/-- The sole scalar operand, when present. The only legal broadcasts are
one bare register or one word. -/
def Action.arg : Action n m → Option (Expr n true)
  | .assign _ (.reg a) => some (.reg a)
  | .assign _ (.lit k) => some (.lit k)
  | .assign _ (.load a) | .store a _ => some a
  | _ => none

def Action.transfer : Action n m → Option (Expr n true)
  | .assign _ (.load a) | .store a _ => some a
  | _ => none

def Action.setup (a : Action n m) : Result :=
  a.arg.elim ⟨⟨[], true⟩, 0, n⟩ fun e => e.expand n n 0

def Action.ok (a : Action n m) : Bool := a.setup.ok && a.transfer.all checkAddress

/-- Source guards, including the four RAM positions only for direct
literal transfers. In particular `v = 4093` is a valid broadcast. -/
structure Action.Safe (a : Action n m) : Prop where
  limits : ∀ e, a.arg = some e → n + e.need ≤ 27 ∧ e.depth ≤ 16
  literal : ∀ v, a.transfer = some (.lit v) → ∀ i : Lane, Ram (v.val + i.val)

private theorem transfer_ok (e : Option (Expr n true)) :
    e.all checkAddress = true ↔ ∀ v, e = some (.lit v) → ∀ i : Lane, Ram (v.val + i.val) := by
  cases e with
  | none => simp
  | some e => cases e <;> simp [checkAddress, literalOK_iff]

theorem Action.ok_iff (a : Action n m) (homes : n ≤ 26) : a.ok = true ↔ a.Safe := by
  have setup_ok : a.setup.ok = true ↔ ∀ e, a.arg = some e → n + e.need ≤ 27 ∧ e.depth ≤ 16 := by
    unfold setup
    cases a.arg with
    | none => simp
    | some e => simp [e.ok_iff n n 0 (by omega) (by decide)]
  rw [ok, Bool.and_eq_true, transfer_ok, setup_ok]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.limits, h.literal⟩⟩

theorem Action.Safe.basic {a : Action n m} (h : a.Safe) :
    ∀ b ∈ a.setup.code, NativePass.Admitted (.basic b) := by
  unfold setup
  cases hit : a.arg with
  | none => simp
  | some e => exact (e.admitted n n 0 (Nat.le_refl _) (h.limits e hit).1 (.inl rfl)).2

/-- The scalar result is either a declared register or the first scratch
register. Deeper transient operands have their own admission checks. -/
def Action.src (a : Action n m) (homes : n ≤ 26) : Fin 27 :=
  ⟨a.setup.src, by
    unfold setup
    cases a.arg with
    | none => exact Nat.zero_lt_succ _
    | some e => cases e <;> simp [Expr.expand] <;> omega⟩

theorem Action.operand (a : Action n m) (homes : n ≤ 26) (s : Isa.MSt)
    {e : Expr n true} (h : a.arg = some e) :
    let t := run a.setup.code s
    t.regs (a.src homes).val = e.eval (view n s) ∧ view n t = view n s := by
  have red := e.correct n n 0 s (Nat.le_refl _)
  simp only [src, setup, h, Option.elim_some]
  refine ⟨red.value, State.ext ?_ red.memory⟩
  funext r
  exact red.frame r.val (.inl r.isLt) (.inl (Nat.ne_of_lt r.isLt))

/-- No clamping or truncation. Both physical range proofs follow from
the two declarations. The store's vector source goes in the `d` field. -/
def Action.plan (a : Action n m) (homes : n ≤ 26) (groups : m ≤ 16) : Plan :=
  match a with
  | .assign d (.mov x) => .mov (d.castLE groups) (x.castLE groups)
  | .assign d (.complement x) => .complement (d.castLE groups) (x.castLE groups)
  | .assign d (.reg _) | .assign d (.lit _) => .splat (d.castLE groups) (a.src homes)
  | .assign d (.load _) => .load (d.castLE groups) (a.src homes)
  | .store _ d => .store (d.castLE groups) (a.src homes)
  | .assign d (.bin f x y) => .bin f (d.castLE groups) (x.castLE groups) (y.castLE groups)

theorem Action.valid (a : Action n m) (homes : n ≤ 26) (groups : m ≤ 16) :
    (a.plan homes groups).Valid m := by
  cases a with
  | store _ d => exact d.isLt
  | assign d rhs =>
    cases rhs with
    | mov x | complement x => exact ⟨d.isLt, x.isLt⟩
    | bin _ x y => exact ⟨d.isLt, x.isLt, y.isLt⟩
    | _ => exact d.isLt

/-- Record writes in `vector_assignment`, `single` and `memory_op`,
independent of both `Plan` and its encoder. -/
def Action.record : Action n m → List Nat
  | .assign d (.mov x) => [17, d.val, x.val, 0]
  | .assign d (.complement x) => [18, d.val, x.val, 0]
  | .assign d (.reg x) => [19, d.val, x.val, 0]
  | .assign d (.lit _) => [19, d.val, n, 0]
  | .assign d (.load e) => [20, d.val, (e.expand n n 0).src, 0]
  | .store e x => [21, x.val, (e.expand n n 0).src, 0]
  | .assign d (.bin f x y) =>
    let op := match f with
      | .add => 22 | .sub => 23 | .mul => 24 | .band => 25
      | .bor => 26 | .bxor => 27 | .shl => 28 | .shr => 29
    [op, d.val, x.val, y.val]

theorem Action.cells (a : Action n m) (homes : n ≤ 26) (groups : m ≤ 16) :
    (a.plan homes groups).cells = a.record := by
  cases a with
  | store => rfl
  | assign d rhs => cases rhs with
    | bin f _ _ => cases f <;> rfl
    | _ => rfl

/-- Fences, in addition to the scalar operand setup. -/
def Action.slots (a : Action n m) : Nat := if a.transfer.isSome then 8 else 1

theorem Action.width (a : Action n m) (homes : n ≤ 26) (groups : m ≤ 16) :
    (a.plan homes groups).width = a.slots := by
  cases a with
  | store => rfl
  | assign _ rhs => cases rhs <;> rfl

end FormLang.Stage2.NamedVector
