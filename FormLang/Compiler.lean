import FormLang.Isa

/-!
# Source language, its cost semantics, and a verified compiler to the ISA

Source statements: basic instructions, sequencing, `ifz` branches, `while`
loops, and inline `asm` blocks (which carry ISA semantics, not trust). The
source cost semantics charges control flow exactly what it costs on the
machine: one branch per decision and one jump per taken back edge or else-exit.

Main theorem (`compile_correct`): every source run is an ISA run of the compiled
code, placed anywhere in any code image, with the **same final state and exactly
the same cost vector**.
-/

set_option linter.deprecated false

namespace FormLang.Isa

inductive Stmt where
  | basic (b : Basic)
  | seq (s t : Stmt)
  | ifz (r : Nat) (s t : Stmt)
  | whilenz (r : Nat) (s : Stmt)
  | asm (D : List Instr)

mutual
def compile : Stmt → List Instr
  | .basic b => [.basic b]
  | .seq s t => compile s ++ compile t
  | .ifz r s t =>
    (([.bz r ((compile t).length + 2)] ++ compile t) ++ [.jmp ((compile s).length + 1)]) ++ compile s
  | .whilenz r s =>
    ([.bz r ((compile s).length + 2)] ++ compile s) ++ [.jmp (-((compile s).length + 1 : Int))]
  | .asm D => D
end

/-- Source big-step semantics with exact costs (divergence = no derivation). -/
inductive Eval : Stmt → MSt → MSt → Cost Res → Prop where
  | basic {b st} : Eval (.basic b) st (execB b st) (bcost b)
  | seq {s t st st1 st2 c1 c2} : Eval s st st1 c1 → Eval t st1 st2 c2 →
      Eval (.seq s t) st st2 (c1 + c2)
  | ifz_z {r s t st st' c} : st.regs r = 0 → Eval s st st' c → Eval (.ifz r s t) st st' (brC + c)
  | ifz_nz {r s t st st' c} : st.regs r ≠ 0 → Eval t st st' c →
      Eval (.ifz r s t) st st' (brC + c + brC)
  | w_z {r s st} : st.regs r = 0 → Eval (.whilenz r s) st st brC
  | w_nz {r s st st1 st2 c1 c2} : st.regs r ≠ 0 → Eval s st st1 c1 →
      Eval (.whilenz r s) st1 st2 c2 → Eval (.whilenz r s) st st2 (brC + c1 + brC + c2)
  | asm {D st st' c} : Steps D 0 st D.length st' c → Eval (.asm D) st st' c

theorem CodeAt.one {C : List Instr} {p : Int} {i : Instr} (h : CodeAt C p [i]) :
    Isa.fetch C p = some i := by
  have := CodeAt.fetch (k := 0) (i := i) h (by simp [Isa.fetch])
  simpa using this

theorem step_one {C : List Instr} {p : Int} {i : Instr} {st : MSt} (h : CodeAt C p [i]) :
    Steps C p st (stepI i p st).1 (stepI i p st).2.1 (stepI i p st).2.2 :=
  Steps.single h.one

/-- **Compiler correctness with exact cost preservation.** -/
theorem compile_correct {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c) :
    ∀ {C : List Instr} {pos : Int}, CodeAt C pos (compile s) →
      Steps C pos st (pos + (compile s).length) st' c := by
  induction h with
  | basic =>
    intro C pos hc
    exact (step_one hc).cast rfl (by simp [stepI, compile]) rfl
  | seq _ _ ih1 ih2 =>
    intro C pos hc
    simp only [compile] at hc ⊢
    have h1 := ih1 hc.left
    have h2 := ih2 hc.right
    exact (h1.trans h2).cast rfl (by simp; omega) rfl
  | @ifz_z r s t st st' c hz _ ih =>
    intro C pos hc
    simp only [compile] at hc ⊢
    have hb := step_one (st := st) hc.left.left.left
    simp only [stepI, hz, if_true] at hb
    have hs := ih hc.right
    refine (hb.trans (hs.cast ?_ rfl rfl)).cast rfl ?_ rfl
    · simp; omega
    · simp; omega
  | @ifz_nz r s t st st' c hz _ ih =>
    intro C pos hc
    simp only [compile] at hc ⊢
    have hb := step_one (st := st) hc.left.left.left
    simp only [stepI, hz, if_false] at hb
    have ht := ih hc.left.left.right
    have hj := step_one (st := st') hc.left.right
    simp only [stepI] at hj
    refine ((hb.trans (ht.cast ?_ rfl rfl)).trans (hj.cast ?_ rfl rfl)).cast rfl ?_ rfl
    · simp
    · simp; omega
    · simp; omega
  | @w_z r s st hz =>
    intro C pos hc
    simp only [compile] at hc ⊢
    have hb := step_one (st := st) hc.left.left
    simp only [stepI, hz, if_true] at hb
    exact hb.cast rfl (by simp; omega) rfl
  | @w_nz r s st st1 st2 c1 c2 hz _ _ ih1 ih2 =>
    intro C pos hc
    have hc' := hc
    simp only [compile] at hc
    have hb := step_one (st := st) hc.left.left
    simp only [stepI, hz, if_false] at hb
    have hs := ih1 hc.left.right
    have hj := step_one (st := st1) hc.right
    simp only [stepI] at hj
    have hl := ih2 hc'
    refine (((hb.trans (hs.cast ?_ rfl rfl)).trans (hj.cast ?_ ?_ rfl)).trans hl).cast rfl rfl ?_
    · simp
    · simp; omega
    · simp only [List.length_append, List.length_singleton]; push_cast; omega
    · simp only [Cost.add_assoc]
  | asm hs =>
    intro C pos hc
    exact (hs.shift hc).cast (by omega) rfl rfl

/-- Whole-program form: the compiled image runs from pc 0 to its end. -/
theorem compile_run {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c) :
    Steps (compile s) 0 st (compile s).length st' c :=
  (compile_correct h (codeAt_self _)).cast (by omega) (by omega) rfl

/-- **The machine agrees with the source, exactly.** Any ISA run of the compiled
code to its end has the source's final state and cost. -/
theorem machine_eq_source {s : Stmt} {st st' st'' : MSt} {c c' : Cost Res} (h : Eval s st st' c)
    (hm : Steps (compile s) 0 st (compile s).length st'' c') : st'' = st' ∧ c' = c :=
  Steps.det (fetch_end _) hm (compile_run h)

/-- **Source determinism** (state and cost), via the machine. -/
theorem Eval.det {s : Stmt} {st st1 st2 : MSt} {c1 c2 : Cost Res} (h1 : Eval s st st1 c1)
    (h2 : Eval s st st2 c2) : st1 = st2 ∧ c1 = c2 :=
  Steps.det (fetch_end _) (compile_run h1) (compile_run h2)

/-- **Separate compilation.** Modules compiled independently and linked by
concatenation behave and cost exactly as their sequential composition. -/
theorem link {s t : Stmt} {st st1 st2 : MSt} {c1 c2 : Cost Res} (h1 : Eval s st st1 c1)
    (h2 : Eval t st1 st2 c2) :
    Steps (compile s ++ compile t) 0 st (compile s ++ compile t).length st2 (c1 + c2) :=
  compile_run (s := .seq s t) (.seq h1 h2)

end FormLang.Isa
