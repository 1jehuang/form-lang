import FormLang.Refine

/-!
# Zero runtime cost: ghost erasure and proof-justified check removal

* Ghost state lives beside real state. Ghost operations update only ghost state
  and cost nothing; branches read only real state. Erasing ghost code leaves real
  behaviour and cost exactly unchanged (`erase_sim`).
* A runtime check that a proven invariant makes redundant is removed: the
  shipped program reaches the same state and saves exactly the check's cost.
-/

namespace FormLang
variable {R : Type}

section Ghost
variable (I : Iface R) (G : Type) (gstep : G → G)

/-- The interface extended with ghost state: `some o` is real, `none` is a ghost update. -/
def withGhost : Iface R where
  Op := Option I.Op
  St := I.St × G
  step
    | some o, sg => (((I.step o sg.1).1, sg.2), (I.step o sg.1).2)
    | none, sg => ((sg.1, gstep sg.2), 0)

/-- Ghost-annotated source, branching on real state only, lifted to run with ghosts. -/
def lift : Prog (Option I.Op) I.St → Prog (Option I.Op) (I.St × G)
  | .op o => .op o
  | .skip => .skip
  | .seq p q => .seq (lift p) (lift q)
  | .ite c p q => .ite (fun sg => c sg.1) (lift p) (lift q)
  | .rep n p => .rep n (lift p)

/-- Erase ghost operations: what actually ships. -/
def erase : Prog (Option I.Op) I.St → Prog I.Op I.St
  | .op (some o) => .op o
  | .op none => .skip
  | .skip => .skip
  | .seq p q => .seq (erase p) (erase q)
  | .ite c p q => .ite c (erase p) (erase q)
  | .rep n p => .rep n (erase p)

/-- **Erasure is exact**: the shipped program has the real behaviour and exactly
the cost of the ghost-annotated one. -/
theorem erase_sim : ∀ P, Sim Prod.fst (exec (withGhost I G gstep).step (lift I G P))
    (exec I.step (erase I P)) := by
  intro P
  induction P with
  | op o => cases o with
    | some o => intro _; exact ⟨rfl, rfl⟩
    | none => intro _; exact ⟨rfl, rfl⟩
  | skip => intro _; exact ⟨rfl, rfl⟩
  | seq p q hp hq => exact sim_seq hp hq
  | ite c p q hp hq =>
    intro sg; simp only [lift, erase, exec]
    by_cases hc : c sg.1 = true
    · simp only [hc, ite_true]; exact hp sg
    · simp only [hc]; exact hq sg
  | rep n p hp => exact sim_iter hp n
end Ghost

/-! ## Proven invariants remove runtime checks -/

section Check
variable {Op St : Type} (step : Op → St → St × Cost R)

/-- `chk` is a runtime check: on states satisfying `Inv` it changes nothing and costs `k`. -/
theorem remove_check {chk : Op} {Inv : St → Prop} {k : Cost R}
    (hchk : ∀ s, Inv s → step chk s = (s, k)) (p : Prog Op St) (s : St) (hs : Inv s) :
    (exec step (.seq (.op chk) p) s).1 = (exec step p s).1 ∧
    (exec step (.seq (.op chk) p) s).2 = k + (exec step p s).2 := by
  simp [exec, seqC, hchk s hs]

end Check
end FormLang
