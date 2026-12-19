import FormLang.Stage2.HostedProofRun
import FormLang.Stage2.HostedProofGuardsSpec

/-! The frame checks leave all live state intact. Each head check is a
checked branch on the actual operands: failure halts immediately and the
continuation is required only if the check passes. In particular we never
assume a bound on an arbitrary parser word just to get a safe execution. -/
namespace FormLang.Stage2.HostedProof.Guards
open NamedControl
open HostPort (SafeExpr)

structure Same (s t : St) : Prop where
  mem : t.mem = s.mem
  reg : ∀ i, i ≠ R.n → i ≠ R.p → i ≠ R.goal → t.regs i = s.regs i

/-- Frame validation never modifies RAM. Passing the checks reaches the
kind-specific receipt code; failing them halts before writing any receipt. -/
def Tested (p dst : Code) (s : St) (P : Prop) : Prop :=
  ∃ t, Same s t ∧ ((P ∧ Run p s dst t []) ∨ (¬P ∧ Run p s B.halt t []))

variable {s t u : St} {p q dst : Code} {P Q : Prop} {i : Fin 22} {e : NamedScalar.Expr 22 true}
  {v : Nat} {a : Test 22}

theorem Same.refl : Same s s := ⟨rfl,fun _ _ _ _ => rfl⟩

theorem Same.trans (first : Same s t) (next : Same t u) : Same s u :=
  ⟨next.mem.trans first.mem,fun j n b g => (next.reg j n b g).trans (first.reg j n b g)⟩

theorem Same.scratch (temp : i = R.n ∨ i = R.p ∨ i = R.goal) : Same s (setReg s i v) := by
  refine ⟨rfl,fun j n b g => ite_eq_right ?_⟩
  rcases temp with rfl | rfl | rfl <;> assumption

theorem Tested.via (path : Run p s q t []) (same : Same s t) (tail : Tested q dst t P) :
    Tested p dst s P := by
  obtain ⟨u,rest,⟨ok,yes⟩ | ⟨bad,no⟩⟩ := tail
  · exact ⟨u,same.trans rest,.inl ⟨ok,Run.silentThen path yes⟩⟩
  · exact ⟨u,same.trans rest,.inr ⟨bad,Run.silentThen path no⟩⟩

theorem Tested.assign (temp : i = R.n ∨ i = R.p ∨ i = R.goal) (safe : SafeExpr e s)
    (value : e.eval s = v) (tail : Tested p dst (setReg s i v) P) :
    Tested (.scalar (.assign i e) :: p) dst s P := by
  subst v; exact via (Run.assign safe Run.refl) (.scratch temp) tail

theorem Tested.branch (test : a.holds s = false ↔ P) (left : SafeExpr a.lhs s)
    (right : SafeExpr a.rhs s) (tail : P → Tested p dst s Q) :
    Tested (.branch a Label.halt.bytes :: p) dst s (P ∧ Q) := by
  cases hit : a.holds s with
  | false =>
    have ok := test.mp hit
    rw [and_iff_right ok]
    exact via (Run.no hit left right Run.refl) .refl (tail ok)
  | true =>
    exact ⟨s,.refl,.inr ⟨fun h => Bool.false_ne_true ((test.mpr h.1).symm.trans hit),
      Run.yes (l := .halt) hit left right Run.refl⟩⟩

theorem Tested.last (test : a.holds s = false ↔ P) (left : SafeExpr a.lhs s)
    (right : SafeExpr a.rhs s) (done : Run p s dst s []) :
    Tested (.branch a Label.halt.bytes :: p) dst s P := by
  rw [← and_true P]
  exact branch test left right fun _ => ⟨s,.refl,.inl ⟨trivial,done⟩⟩

variable {x y b c : Nat}

theorem miss_lt (l : x = b) (r : y = c) : decide (x < y) = false ↔ c ≤ b := by simp [l,r]

theorem miss_gt (l : x = b) (r : y = c) : decide (x > y) = false ↔ b ≤ c := by simp [l,r]

theorem miss_ne (l : x = b) (r : y = c) : decide (x ≠ y) = false ↔ b = c := by simp [l,r]

theorem miss_zero (x : Nat) : decide (x = 0) = false ↔ 0 < x := by simp [Nat.pos_iff_ne_zero]

end FormLang.Stage2.HostedProof.Guards
