import FormLang.Machine.RVScalar

namespace FormLang.Machine.RVWrap
open Isa Backend.Rv64 Stage2 Stage2.NativeBootstrap

/-- Only ADD departs from natural-number semantics. -/
def ordinary : Instr → Bool
  | .basic (.add ..) => false
  | _ => true

def addState (s : MSt) (d a b : Nat) : MSt :=
  { s with regs := upd s.regs d ((s.regs a + s.regs b) % W) }

/-- Memory bounds are checked at execution, not on unreachable rows. -/
inductive Step (N : Nat) : Instr → Int → MSt → Int → MSt → Prop where
  | normal {i p s q u c} : ordinary i = true → Safe N i s → stepI i p s = (q,u,c) →
      Step N i p s q u
  | add {d a b p s} : Step N (.basic (.add d a b)) p s (p+1) (addState s d a b)

theorem wr_add (a b : Nat) : wr ((a : Int) + b) = (a + b) % W := by
  rw [← Int.natCast_add]
  unfold wr
  exact congrArg Int.toNat (Int.natCast_emod (a+b) W).symm |>.trans (Int.toNat_natCast _)

theorem Step.simulate {C P gp N i p s q u t} (ok : lowerA C = .ok P)
    (read : fetch C p = some i) (h : Step N i p s q u) (rel : Rel gp N s t) :
    ∃ v, RSteps P (start C p.toNat) t (start C q.toNat) v (rvLen i) ∧
      Rel gp N u v ∧ 0 ≤ q ∧ q ≤ C.length := by
  obtain ⟨lo, lt, idx⟩ := fetch_some read
  cases h with
  | normal _ safe eq =>
    exact sim ok (.step read eq safe .refl) t lo (by omega) rel
  | @add d a b =>
    rw [List.getElem?_eq_getElem lt] at idx
    have hi := Option.some.inj idx
    obtain ⟨L, pre, post, lowered, layout, offset⟩ :=
      (lowerFrom_layout C C 0 P ok).1 p.toNat lt
    simp only [Nat.zero_add, hi] at lowered
    have len := lowerI_len lowered
    have off : pre.length = start C p.toNat := offset
    have succ := start_succ C lt
    rw [hi] at succ
    simp only [lowerI, lowerUsing] at lowered
    obtain ⟨hd, ha, hb, rfl⟩ := lowerB_add lowered
    have run := run_seq P post _ pre t layout (by simp [isSeq])
    rw [off, len] at run
    rw [show (p+1).toNat = p.toNat + 1 by omega]
    rw [succ, Int.natCast_add]
    refine ⟨_, run, ?_, by omega, by omega⟩
    simp only [execL, List.foldl_cons, List.foldl_nil, exec1, rel.rd ha, rel.rd hb, addState]
    rw [wr_add]
    exact rel.set hd (Nat.mod_lt _ (by decide))

end FormLang.Machine.RVWrap
