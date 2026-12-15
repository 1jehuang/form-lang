import FormLang.Backend.X64Sys

namespace FormLang.Backend.X64.Branch
open Isa FormLang.Sys FormLang.Sys.ByteMem

/-- Final state and executed instruction count, meaningful on `simple` statements. -/
def bill : Stmt → MSt → MSt × Nat
  | .basic b, s => (execB b s, xLen (.basic b))
  | .seq a b, s =>
    let x := bill a s
    let y := bill b x.1
    (y.1, x.2 + y.2)
  | .ifz r a b, s =>
    if s.regs r = 0 then
      let x := bill a s
      (x.1, 2 + x.2)
    else
      let y := bill b s
      (y.1, 2 + y.2 + 1)
  | _, s => (s, 0)

def simple : Stmt → Bool
  | .basic _ | .asm [] => true
  | .seq a b | .ifz _ a b => simple a && simple b
  | _ => false

/-- The zero path skips the jump that the nonzero path executes. -/
theorem exact {E s st u c} (h : GEval (SafeG E) s st u c) (ok : simple s = true) :
    (bill s st).1 = u ∧ ∀ {C : List Instr} {pos : Int}, CodeAt C pos (compile s) →
      SRun C E pos st (pos + (compile s).length) u c (bill s st).2 := by
  induction h with
  | basic hg =>
    refine ⟨rfl, fun hc => ?_⟩
    exact (SRun.one hc.one hg).cast rfl (by simp [stepI, compile]) rfl
  | seq _ _ ih1 ih2 =>
    simp only [simple, Bool.and_eq_true] at ok
    obtain ⟨e1, r1⟩ := ih1 ok.1
    obtain ⟨e2, r2⟩ := ih2 ok.2
    simp only [bill, e1]
    refine ⟨e2, fun hc => ?_⟩
    simp only [compile] at hc ⊢
    exact ((r1 hc.left).trans (r2 hc.right)).cast rfl (by simp; omega) rfl
  | @ifz_z r s t st st' c hz _ ih =>
    simp only [simple, Bool.and_eq_true] at ok
    obtain ⟨e, run⟩ := ih ok.1
    simp only [bill, hz, ite_true]
    refine ⟨e, fun hc => ?_⟩
    simp only [compile] at hc ⊢
    have hb := SRun.one (E := E) (s := st) hc.left.left.left.one trivial
    simp only [stepI, hz, ite_true] at hb
    refine (hb.trans ((run hc.right).cast ?_ rfl rfl)).cast rfl ?_ rfl
    · simp; omega
    · simp; omega
  | @ifz_nz r s t st st' c hz _ ih =>
    simp only [simple, Bool.and_eq_true] at ok
    obtain ⟨e, run⟩ := ih ok.2
    simp only [bill, hz, ite_false]
    refine ⟨e, fun hc => ?_⟩
    simp only [compile] at hc ⊢
    have hb := SRun.one (E := E) (s := st) hc.left.left.left.one trivial
    simp only [stepI, hz, ite_false] at hb
    have ht := run hc.left.left.right
    have hj := SRun.one (E := E) (s := st') hc.left.right.one trivial
    simp only [stepI] at hj
    refine ((hb.trans (ht.cast ?_ rfl rfl)).trans (hj.cast ?_ rfl rfl)).cast rfl ?_ rfl
    · simp
    · simp; omega
    · simp; omega
  | w_z | w_nz => simp [simple] at ok
  | skip => exact ⟨rfl, fun _ => SRun.refl.cast rfl (by simp [compile]) rfl⟩

end FormLang.Backend.X64.Branch
