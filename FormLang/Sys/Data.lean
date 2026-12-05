import FormLang.Sys.Call

/-!
# Tagged unions and `match`

Representation: a value of a tagged union is a block of words, word 0 holds
the constructor tag (`0, 1, ...`), words `1..k` the constructor's fields.

* `construct p tag fs`: `li; st` for the tag, then `li; add; st` per field.
* `getField p i`: `li; add; ld` (field `i` lives at `p + 1 + i`).
* `matchTag p arms`: one `ld` of the tag, then the return-tag dispatch chain
  of `Call.disp` (shared with calls): arm `j` costs exactly `dcost j`, that
  is `j+1` tag tests and `j` else-jumps on top of the arm itself.

`match_eval` / `Triple.matchT`: the match runs exactly the arm selected by
the tag, at exact cost `ld + dcost j c`, carried to the ISA by
`compile_correct`. `match_stuck`: a tag with no arm runs nothing (falls
through), so exhaustiveness is a precondition, not a hidden trap.

Example: `Shape = circle r | rect w h`, `measure` computes `2r` or `w + h`.
`measure_circle` / `measure_rect`: exact results and costs for every input,
on the machine.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace FormLang.Sys.Data
open FormLang.Isa FormLang.Sys FormLang.Sys.Call

/-! ## Statement level -/

/-- `ld x [ptr]; dispatch on x` (scratch `t`). -/
def matchS (x t ptr : Nat) (arms : List Stmt) : Stmt := .seq (.basic (.ld x ptr)) (disp x t 0 arms)

/-- Cost of the tag load. -/
def ldC : Cost Res := bcost (.ld 0 0)

/-- **Match semantics.** With tag `j` at `[ptr]`, the match runs arm `j`
(with `x = j`, `t = 0`) and costs exactly `ldC + dcost j c`. -/
theorem match_eval {x t ptr j : Nat} {arms : List Stmt} {b : Stmt} {st st' : MSt} {c : Cost Res}
    (hxt : x ≠ t) (htag : st.mem (st.regs ptr) = j) (hb : arms[j]? = some b)
    (he : Eval b (clr t (execB (.ld x ptr) st)) st' c) :
    Eval (matchS x t ptr arms) st st' (ldC + dcost j c) :=
  .seq .basic (disp_eval x t hxt arms 0 j _ st' b c (by simp [execB, upd, htag]) hb he)

/-- A tag with no arm: the chain falls through, no arm runs. -/
theorem disp_none (x t : Nat) (hxt : x ≠ t) : ∀ (arms : List Stmt) (k : Nat) (st : MSt),
    k + arms.length ≤ st.regs x → ∃ st' c, Eval (disp x t k arms) st st' c ∧ st'.mem = st.mem ∧
      st'.regs x = st.regs x
  | [], _, st, _ => ⟨st, 0, .asm .refl, rfl, rfl⟩
  | _ :: arms, k, st, h => by
    let st2 := execB (.sub t x t) (execB (.li t k) st)
    have h2 : st2.regs x = st.regs x := by simp [st2, execB, upd, hxt]
    obtain ⟨st', c, e, hm, hx⟩ := disp_none x t hxt arms (k + 1) st2 (by simp at h; omega)
    refine ⟨st', _, .seq (.seq .basic .basic) (.ifz_nz ?_ e), by rw [hm]; rfl, by rw [hx, h2]⟩
    simp [execB, upd, hxt]; simp at h; omega

theorem match_stuck {x t ptr : Nat} (hxt : x ≠ t) (arms : List Stmt) (st : MSt)
    (h : arms.length ≤ st.mem (st.regs ptr)) :
    ∃ st' c, Eval (matchS x t ptr arms) st st' c ∧ st'.mem = st.mem := by
  obtain ⟨st', c, e, hm, -⟩ := disp_none x t hxt arms 0 (execB (.ld x ptr) st) (by simpa [execB, upd])
  exact ⟨st', _, .seq .basic e, hm⟩

/-- Match as a Hoare rule: if every arm meets `Q` (with the exact match cost
added), the match does, from any state whose tag has an arm. -/
theorem Triple.matchT {x t ptr : Nat} {arms : List Stmt} (hxt : x ≠ t) (R : Nat → MSt → Prop)
    (Q : MSt → Cost Res → Prop)
    (h : ∀ j b, arms[j]? = some b → Triple (R j) b (fun s c => Q s (ldC + dcost j c))) :
    Triple (fun st => ∃ j b, st.mem (st.regs ptr) = j ∧ arms[j]? = some b ∧
      R j (clr t (execB (.ld x ptr) st))) (matchS x t ptr arms) Q := fun _ ⟨j, b, ht, hb, hr⟩ =>
  let ⟨st', _, e, q⟩ := h j b hb _ hr
  ⟨st', _, match_eval hxt ht hb e, q⟩

/-! ## `Sys` front end -/

/-- Write tag and fields of a union value at `p`. -/
def construct (p : Exp) (tag : Nat) (fs : List Exp) : Sys Unit := do
  store p (← imm tag)
  let rec go : Nat → List Exp → Sys Unit
    | _, [] => pure ()
    | i, f :: fs => do let a ← add p (← imm (i + 1)); store a f; go (i + 1) fs
  go 0 fs

/-- Field `i` of the union value at `p`. -/
def getField (p : Exp) (i : Nat) : Sys Exp := do load (← add p (← imm (i + 1)))

/-- Generate each arm as a separate block (structural, so it reduces by `rfl`). -/
def blocks : List (Sys Unit) → Sys (List Stmt)
  | [] => pure []
  | a :: as => do let (_, s) ← block a; let ss ← blocks as; pure (s :: ss)

/-- `match [p] with | 0 => arms[0] | 1 => arms[1] ...` -/
def matchTag (p : Exp) (arms : List (Sys Unit)) : Sys Unit := do
  let x ← fresh
  let t ← fresh
  let bs ← blocks arms
  emit (matchS x.reg t.reg p.reg bs)

/-! ## Example: `Shape = circle r | rect w h` -/

def circleTag : Nat := 0
def rectTag : Nat := 1

/-- `r0` points at a shape; the result lands in `r16`. -/
def measure : Sys Unit := do
  let out ← var 0
  matchTag (arg 0)
    [ do let r ← getField (arg 0) 0; setAdd out r r,
      do let w ← getField (arg 0) 0; let h ← getField (arg 0) 1; setAdd out w h ]

def circleArm : Stmt :=
  .seq (.seq (.seq (.basic (.li 19 1)) (.basic (.add 20 0 19))) (.basic (.ld 21 20))) (.basic (.add 16 21 21))
def rectArm : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.seq (.basic (.li 22 1)) (.basic (.add 23 0 22))) (.basic (.ld 24 23)))
    (.basic (.li 25 2))) (.basic (.add 26 0 25))) (.basic (.ld 27 26))) (.basic (.add 16 24 27))

theorem measure_code : gen measure = .seq (.basic (.li 16 0)) (matchS 17 18 0 [circleArm, rectArm]) := by
  simp [measure, matchTag, blocks, block, getField, var, imm, add, load, setAdd, emit, fresh, gen, arg,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadState.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
    MonadStateOf.modifyGet, Functor.map, matchS, disp, circleArm, rectArm]

def circleCost : Cost Res := bcost (.li 0 0) + (ldC + dcost 0 (scost circleArm))
def rectCost : Cost Res := bcost (.li 0 0) + (ldC + dcost 1 (scost rectArm))

theorem circleCost_eq : circleCost = mk 9 2 0 1 := by simp_cost
theorem rectCost_eq : rectCost = mk 16 3 0 3 := by simp_cost

/-- **Circle arm, every state.** Tag `0` at `[r0]`: result `2r`, exact cost. -/
theorem measure_circle (st : MSt) (h : st.mem (st.regs 0) = circleTag) :
    ∃ st', Steps (compile (gen measure)) 0 st (compile (gen measure)).length st' (mk 9 2 0 1) ∧
      st'.regs 16 = 2 * st.mem (st.regs 0 + 1) ∧ st'.mem = st.mem := by
  let st0 := execB (.li 16 0) st
  have he := match_eval (x := 17) (t := 18) (ptr := 0) (arms := [circleArm, rectArm]) (st := st0)
    (j := 0) (by decide) (by simpa [st0, execB, upd, circleTag, rectTag] using h) rfl (straight_eval circleArm rfl _)
  have hm : Eval (gen measure) st _ _ := measure_code ▸ Eval.seq .basic he
  have hs : Steps (compile (gen measure)) 0 st (compile (gen measure)).length _ circleCost := sys_correct measure hm
  rw [circleCost_eq] at hs
  refine ⟨_, hs, ?_, ?_⟩ <;>
    simp [st0, srun, circleArm, execB, clr, upd] <;> omega

/-- **Rect arm, every state.** Tag `1` at `[r0]`: result `w + h`, exact cost. -/
theorem measure_rect (st : MSt) (h : st.mem (st.regs 0) = rectTag) :
    ∃ st', Steps (compile (gen measure)) 0 st (compile (gen measure)).length st' (mk 16 3 0 3) ∧
      st'.regs 16 = st.mem (st.regs 0 + 1) + st.mem (st.regs 0 + 2) ∧ st'.mem = st.mem := by
  let st0 := execB (.li 16 0) st
  have he := match_eval (x := 17) (t := 18) (ptr := 0) (arms := [circleArm, rectArm]) (st := st0)
    (j := 1) (by decide) (by simpa [st0, execB, upd, circleTag, rectTag] using h) rfl (straight_eval rectArm rfl _)
  have hm : Eval (gen measure) st _ _ := measure_code ▸ Eval.seq .basic he
  have hs : Steps (compile (gen measure)) 0 st (compile (gen measure)).length _ rectCost := sys_correct measure hm
  rw [rectCost_eq] at hs
  refine ⟨_, hs, ?_, ?_⟩ <;>
    simp [st0, srun, rectArm, execB, clr, upd]

/-- Constructing a rectangle then measuring it (straight-line constructor). -/
def mkRect : Sys Unit := construct (arg 0) rectTag [arg 1, arg 2]

theorem mkRect_cost : costOf mkRect = mk 8 0 3 0 := by simp_cost

theorem mkRect_spec (st : MSt) (h0 : st.regs 0 = 100) :
    let st' := srun (gen mkRect) st
    st'.mem 100 = rectTag ∧ st'.mem 101 = st.regs 1 ∧ st'.mem 102 = st.regs 2 := by
  simp [mkRect, construct, construct.go, gen, srun, execB, upd, h0, imm, add, store, emit, fresh, arg,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadState.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
    MonadStateOf.modifyGet, Functor.map, rectTag]

end FormLang.Sys.Data
