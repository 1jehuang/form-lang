import FormLang.Sys.Core

/-!
# Calls and a bounded stack

The ISA has only relative jumps (`bz`, `jmp`): there is no indirect jump, so
a `ret` cannot jump to an address held in a register. Calls are therefore
compiled with **return-tag dispatch**:

* The program is a list of blocks, numbered `1, 2, ...`. Register `p` (the
  *tag register*) holds the number of the next block to run; `0` means halt.
* `dispatch p t bs = while p ≠ 0 do (if p = 1 then b₁ else if p = 2 then b₂ ...)`.
  Each test is `li t k; sub t p t; bz t` (saturating subtraction: the first
  `k` with `p - k = 0` is `k = p`), so selecting block `k` costs exactly
  `dcost (k-1)`: `k` tests and `k-1` else-jumps.
* A call pushes a return tag on the in-memory stack (`st [sp] tag; sp += 1`)
  and sets `p` to the callee's entry block. A return pops it
  (`sp -= 1; ld p [sp]`). Frames (saved locals) are ordinary stack words.

`BSteps` is the block-level semantics: run the selected block, repeat.
`bsteps_eval` turns a block-level run into an `Eval` of the dispatcher, with
the exact cost, so `compile_correct` carries it to the ISA (`bsteps_isa`).

Example: recursive `tri n = n + tri (n-1)` with a real stack frame per call.
`tri_run`: for every `n`, the result is `tri n`, the cost is exactly
`triCost n` (closed form `triCost_eq`), and the stack never grows past
`2n+1` words: **every memory word outside `[sp₀, sp₀ + 2n + 1)` is unchanged**
(the depth bound, `tri_isa`).
-/

set_option linter.deprecated false

namespace FormLang.Sys.Call
open FormLang.Isa FormLang.Sys

/-! ## Return-tag dispatch -/

/-- The dispatch chain: tests `p = k, k+1, ...` and runs the selected block. -/
def disp (p t : Nat) : Nat → List Stmt → Stmt
  | _, [] => Stmt.skip
  | k, b :: bs => .seq (.seq (.basic (.li t k)) (.basic (.sub t p t))) (.ifz t b (disp p t (k + 1) bs))

/-- The block machine: loop until the tag register is `0`. -/
def dispatch (p t : Nat) (bs : List Stmt) : Stmt := .whilenz p (disp p t 1 bs)

/-- Cost of one tag test (`li` + `sub`). -/
def lisub : Cost Res := bcost (.li 0 0) + bcost (.sub 0 0 0)

/-- Exact cost of selecting the block at index `j` (tag `j+1`) and running it at cost `c`. -/
def dcost : Nat → Cost Res → Cost Res
  | 0, c => lisub + (brC + c)
  | j + 1, c => lisub + (brC + dcost j c + brC)

/-- The scratch register `t` is `0` when a selected block starts. -/
def clr (t : Nat) (st : MSt) : MSt := { st with regs := upd st.regs t 0 }

theorem disp_eval (p t : Nat) (hpt : p ≠ t) : ∀ (bs : List Stmt) (k j : Nat) (st st' : MSt)
    (b : Stmt) (c : Cost Res), st.regs p = k + j → bs[j]? = some b → Eval b (clr t st) st' c →
    Eval (disp p t k bs) st st' (dcost j c)
  | [], _, _, _, _, _, _, _, h, _ => by simp at h
  | b0 :: bs, k, j, st, st', b, c, hp, hb, he => by
    let st2 : MSt := execB (.sub t p t) (execB (.li t k) st)
    have hr2 : st2.regs = upd st.regs t j := by
      funext x; simp [st2, execB, upd, hpt, hp]; split <;> simp_all
    have hc : clr t st2 = clr t st := by
      simp only [clr]; rw [hr2]; congr 1; funext x; simp [upd]; split <;> rfl
    have hpre : Eval (.seq (.basic (.li t k)) (.basic (.sub t p t))) st st2 lisub := .seq .basic .basic
    cases j with
    | zero =>
      simp at hb; subst hb
      have : st2 = clr t st := by
        simp only [clr]; rw [← hr2]; rfl
      exact .seq hpre (.ifz_z (by rw [hr2]; simp [upd]) (this ▸ he))
    | succ j =>
      simp at hb
      have ih := disp_eval p t hpt bs (k + 1) j st2 st' b c
        (by simp [st2, execB, upd, hpt, hp]; omega) hb (hc ▸ he)
      exact .seq hpre (.ifz_nz (by rw [hr2]; simp [upd]) ih)

/-- Block-level runs: tag `k+1` selects block `bs[k]`, which runs on `clr t st`. -/
inductive BSteps (p t : Nat) (bs : List Stmt) : MSt → MSt → Cost Res → Prop where
  | refl {st} : BSteps p t bs st st 0
  | step {st st1 st2 k b c1 c2} : st.regs p = k + 1 → bs[k]? = some b →
      Eval b (clr t st) st1 c1 → BSteps p t bs st1 st2 c2 →
      BSteps p t bs st st2 (brC + dcost k c1 + brC + c2)

theorem BSteps.trans {p t bs} {a b c : MSt} {c1 c2 : Cost Res}
    (h1 : BSteps p t bs a b c1) (h2 : BSteps p t bs b c c2) : BSteps p t bs a c (c1 + c2) := by
  induction h1 with
  | refl => rw [Cost.zero_add]; exact h2
  | step hp hb he _ ih => rw [Cost.add_assoc]; exact .step hp hb he (ih h2)

theorem BSteps.one {p t bs} {st st1 : MSt} {k : Nat} {b : Stmt} {c : Cost Res}
    (hp : st.regs p = k + 1) (hb : bs[k]? = some b) (he : Eval b (clr t st) st1 c) :
    BSteps p t bs st st1 (brC + dcost k c + brC) := by
  have := BSteps.step hp hb he .refl; rwa [Cost.add_zero] at this

/-- **Dispatch correctness.** A block-level run that ends with tag `0` is a
source run of the dispatcher, costing exactly the block costs plus one exit branch. -/
theorem bsteps_eval {p t : Nat} {bs : List Stmt} (hpt : p ≠ t) {st st' : MSt} {c : Cost Res}
    (h : BSteps p t bs st st' c) (h0 : st'.regs p = 0) : Eval (dispatch p t bs) st st' (c + brC) := by
  induction h with
  | refl => rw [Cost.zero_add]; exact .w_z h0
  | step hp hb he _ ih =>
    have := Eval.w_nz (by omega) (disp_eval p t hpt bs 1 _ _ _ _ _ (by omega) hb he) (ih h0)
    simpa [dispatch, Cost.add_assoc] using this

/-- ... and therefore an ISA run with the same final state and exact cost. -/
theorem bsteps_isa {p t : Nat} {bs : List Stmt} (hpt : p ≠ t) {st st' : MSt} {c : Cost Res}
    (h : BSteps p t bs st st' c) (h0 : st'.regs p = 0) :
    Steps (compile (dispatch p t bs)) 0 st (compile (dispatch p t bs)).length st' (c + brC) :=
  compile_run (bsteps_eval hpt h h0)

/-! ## Call / return primitives (stack pointer `sp`, scratch `t`, tag register `p`) -/

/-- `push r`: `st [sp] r; li t 1; add sp sp t`. -/
def push (sp t r : Nat) : Stmt := .seq (.basic (.st sp r)) (.seq (.basic (.li t 1)) (.basic (.add sp sp t)))
/-- `pop r`: `li t 1; sub sp sp t; ld r sp`. -/
def pop (sp t r : Nat) : Stmt := .seq (.seq (.basic (.li t 1)) (.basic (.sub sp sp t))) (.basic (.ld r sp))
/-- `call f ↩ ret`: push the return tag, jump (by tag) to block `f`. -/
def callS (sp t p f ret : Nat) : Stmt := .seq (.seq (.basic (.li t ret)) (push sp t t)) (.basic (.li p f))
/-- `ret`: pop the return tag into `p`. -/
def retS (sp t p : Nat) : Stmt := pop sp t p

/-- `Sys` front end: emit a block program with an entry call, halting on return. -/
def program (sp t p entry : Nat) (bs : List Stmt) : Sys Unit := do
  emit (callS sp t p entry 0)
  emit (dispatch p t bs)

/-! ## Example: recursive triangle numbers with a stack frame per call

Registers: `r0 = n` (argument, restored on return), `r1` result, `r2 = sp`,
`r3` tag register, `r4` scratch. Block 1 is `tri`, block 2 its continuation. -/

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + tri n

/-- Block 1: `if n = 0 then (r1 := 0; ret) else (push n; n := n-1; call 1 ↩ 2)`. -/
def triEntry : Stmt :=
  .ifz 0 (.seq (.basic (.li 1 0)) (retS 2 4 3))
    (.seq (.seq (push 2 4 0) (.seq (.basic (.li 4 1)) (.basic (.sub 0 0 4)))) (callS 2 4 3 1 2))

/-- Block 2: `pop n; r1 := r1 + n; ret`. -/
def triCont : Stmt := .seq (.seq (pop 2 4 0) (.basic (.add 1 1 0))) (retS 2 4 3)

def triBlocks : List Stmt := [triEntry, triCont]

def triProg : Sys Unit := program 2 4 3 1 triBlocks

theorem triProg_code : gen triProg = .seq (callS 2 4 3 1 0) (dispatch 3 4 triBlocks) := rfl

/-- Exact costs of the three block paths. -/
def cBase : Cost Res := brC + dcost 0 (brC + (bcost (.li 1 0) + (lisub + bcost (.ld 0 0)))) + brC
def cDown : Cost Res := brC + dcost 0 (brC + (((bcost (.st 0 0) + (bcost (.li 0 0) + bcost (.add 0 0 0))) +
    lisub) + ((bcost (.li 0 0) + (bcost (.st 0 0) + (bcost (.li 0 0) + bcost (.add 0 0 0)))) + bcost (.li 0 0))) + brC) + brC
def cUp : Cost Res := brC + dcost 1 ((lisub + bcost (.ld 0 0) + bcost (.add 0 0 0)) + (lisub + bcost (.ld 0 0))) + brC

/-- Exact cost of `tri n` from entry to return (dispatch included). -/
def triCost : Nat → Cost Res
  | 0 => cBase
  | n + 1 => cDown + (triCost n + cUp)

theorem triCost_eq (n : Nat) : triCost n = mk (10 + 33 * n) (1 + 2 * n) (2 * n) (4 + 10 * n) 0 := by
  induction n with
  | zero => apply cost_ext <;> simp [triCost, cBase, dcost, lisub, bcost, brC, mk]
  | succ n ih =>
    rw [triCost, ih]
    apply cost_ext <;> simp [cDown, cUp, dcost, lisub, bcost, brC, mk] <;> omega

/-- **`tri` with a real stack.** Entered at tag 1 with `n` in `r0`, stack
pointer `s` and the caller's return tag `ret` at `[s-1]`: returns (tag `ret`,
`sp = s-1`) with `r1 = tri n`, `r0 = n` restored, at exact cost `triCost n`,
writing only the `2n` stack words `[s, s+2n)`. -/
theorem tri_run : ∀ (n : Nat) (st : MSt), 1 ≤ st.regs 2 → st.regs 0 = n → st.regs 3 = 1 →
    ∃ st', BSteps 3 4 triBlocks st st' (triCost n) ∧ st'.regs 1 = tri n ∧ st'.regs 0 = n ∧
      st'.regs 2 = st.regs 2 - 1 ∧ st'.regs 3 = st.mem (st.regs 2 - 1) ∧
      ∀ j, (j < st.regs 2 ∨ st.regs 2 + 2 * n ≤ j) → st'.mem j = st.mem j
  | 0, st, hs, hn, hp => by
    refine ⟨_, BSteps.one (k := 0) (b := triEntry) hp rfl
      (.ifz_z (by simp [clr, upd, hn]) (.seq .basic (.seq (.seq .basic .basic) .basic))), ?_⟩
    simp [clr, execB, upd, tri, hn]
  | n + 1, st, hs, hn, hp => by
    have hd := BSteps.one (k := 0) (b := triEntry) (st1 := _) (t := 4) (bs := triBlocks) hp rfl
      (.ifz_nz (by simp [clr, upd, hn])
        (.seq (.seq (.seq .basic (.seq .basic .basic)) (.seq .basic .basic))
          (.seq (.seq .basic (.seq .basic (.seq .basic .basic))) .basic)))
    generalize hs1 : execB _ _ = st1 at hd
    have e2 : st1.regs 2 = st.regs 2 + 2 := by subst hs1; simp [execB, clr, upd]
    have e0 : st1.regs 0 = n := by subst hs1; simp [execB, clr, upd, hn]
    have e3 : st1.regs 3 = 1 := by subst hs1; simp [execB, clr, upd]
    have em : ∀ j, st1.mem j = if j = st.regs 2 + 1 then 2 else if j = st.regs 2 then n + 1 else st.mem j := by
      intro j; subst hs1; simp [execB, clr, upd, hn]
    obtain ⟨st2, h2, r1, r0, r2, r3, rm⟩ := tri_run n st1 (by omega) e0 e3
    have m1 := (rm (st.regs 2 + 1) (by omega))
    have m0 := (rm (st.regs 2) (by omega))
    rw [em] at m1 m0; simp at m1 m0
    rw [e2] at r2
    have hu := BSteps.one (k := 1) (b := triCont) (t := 4) (bs := triBlocks) (st := st2)
      (by rw [r3, e2, em]; simp) rfl
      (.seq (.seq (.seq (.seq .basic .basic) .basic) .basic) (.seq (.seq .basic .basic) .basic))
    have hall := hd.trans (h2.trans hu)
    have mm : st2.mem (st.regs 2 - 1) = st.mem (st.regs 2 - 1) := by
      rw [rm _ (by omega), em, if_neg (by omega), if_neg (by omega)]
    refine ⟨_, hall, ?_, ?_, ?_, ?_, ?_⟩
    · simp [clr, execB, upd, tri, r1, r2, m0]; omega
    · simp [clr, execB, upd, r2, m0]
    · simp [clr, execB, upd, r2]
    · simp [clr, execB, upd, r2]; exact mm
    · intro j hj
      simp only [clr, execB]
      rw [rm _ (by omega), em, if_neg (by omega), if_neg (by omega)]

/-- **`tri` on the machine.** From any state with stack pointer `s` in `r2`
and `n` in `r0`, the compiled program halts with `r1 = tri n`, at exact cost
`call + triCost n + exit`, and **the stack depth is bounded**: no word outside
`[s, s + 2n + 1)` changes. -/
theorem tri_isa (st : MSt) :
    ∃ st', Steps (compile (gen triProg)) 0 st (compile (gen triProg)).length st'
        ((bcost (.li 0 0) + (bcost (.st 0 0) + (bcost (.li 0 0) + bcost (.add 0 0 0))) + bcost (.li 0 0))
          + (triCost (st.regs 0) + brC)) ∧
      st'.regs 1 = tri (st.regs 0) ∧
      ∀ j, (j < st.regs 2 ∨ st.regs 2 + 2 * st.regs 0 + 1 ≤ j) → st'.mem j = st.mem j := by
  let st1 := srun (callS 2 4 3 1 0) st
  have hc : Eval (callS 2 4 3 1 0) st st1 _ := straight_eval _ rfl st
  have e2 : st1.regs 2 = st.regs 2 + 1 := by simp [st1, srun, callS, push, execB, upd]
  obtain ⟨st', h, r1, -, -, r3, rm⟩ := tri_run (st.regs 0) st1 (by omega)
    (by simp [st1, srun, callS, push, execB, upd]) (by simp [st1, srun, callS, push, execB, upd])
  have hm1 : ∀ j, st1.mem j = if j = st.regs 2 then 0 else st.mem j := by
    intro j; simp [st1, srun, callS, push, execB, upd]
  have h0 : st'.regs 3 = 0 := by rw [r3, e2, hm1]; simp
  refine ⟨st', ?_, r1, fun j hj => ?_⟩
  · rw [triProg_code]; exact compile_run (.seq hc (bsteps_eval (by decide) h h0))
  · rw [(rm j (by omega)), hm1]; rw [if_neg (by omega)]

end FormLang.Sys.Call
