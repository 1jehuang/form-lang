import FormLang.Backend.X64Proof
import FormLang.Sys.ByteMem

/-!
# Source programs on the x86-64 backend (G1, G10)

`X64Proof.compile_correct` starts from a *safe Isa run* (`SRun`). This module
derives such runs from source runs, so `Stmt` programs and byte programs that
`bcompile` reach the x86 model with their source meaning:

* `gsrun`: a source run whose every basic step meets the backend's side
  conditions (`GEval (SafeG E)`) is a safe run of the compiled image.
* `x64_run`: hence an x86 run of `lowerA (compile s)` from 0 to the final `ret`,
  ending in a state that represents the source result (`Rel`).
* `bx64_correct`: for a byte program `p` with `raise p = some s`, one run gives
  the byte result (`BEval`, via `lower_sim`), the ISA result and the x86 result.
* `descW_x64`: a sub-word leaf (8/16/32-bit field stores and loads), byte, ISA and
  x86 results, exactly 22 x86 instructions.
* `frameZero8_x64`, `bulkCopy8_x64`: the two G4 leaves, for every input meeting
  the stated window preconditions. `frameZero8_lowers`, `bulkCopy8_lowers`: the
  lowerings succeed (checked by evaluation, no `native_decide`).

Retired x86 instruction counts are closed-form: `x64_run_loop` gives
`xs p + k * (xs b + 3) + 2` for a straight prelude `p` and a loop with straight
body `b` run `k` times (`k` fixed by the source cost). `frameZero8_x64` retires
exactly 5639 x86 instructions (to the final `ret`, excluding it),
`bulkCopy8_x64` exactly `14 n + 7`. These count instructions in the model, not
cycles.
-/

set_option linter.deprecated false

namespace FormLang.Backend.X64
open Isa FormLang.Sys FormLang.Sys.ByteMem

/-- The backend's per-step side condition, as a guard on basic instructions. -/
def SafeG (E : Env) (b : Basic) (s : MSt) : Prop := Safe E (.basic b) s

theorem SRun.trans {C : List Instr} {E : Env} {a b d : Int} {s1 s2 s3 : MSt} {c1 c2 : Cost Res}
    {n1 n2 : Nat} (h1 : SRun C E a s1 b s2 c1 n1) (h2 : SRun C E b s2 d s3 c2 n2) :
    SRun C E a s1 d s3 (c1 + c2) (n1 + n2) := by
  induction h1 with
  | refl => rw [Cost.zero_add, Nat.zero_add]; exact h2
  | step hf hs hsafe _ ih =>
    rw [Cost.add_assoc, Nat.add_assoc]; exact .step hf hs hsafe (ih h2)

theorem SRun.cast {C : List Instr} {E : Env} {a b a' b' : Int} {s s' : MSt} {c c' : Cost Res}
    {n : Nat} (h : SRun C E a s b s' c n) (ha : a = a') (hb : b = b') (hc : c = c') :
    SRun C E a' s b' s' c' n := by subst ha hb hc; exact h

theorem SRun.ncast {C : List Instr} {E : Env} {a b : Int} {s s' : MSt} {c : Cost Res}
    {n n' : Nat} (h : SRun C E a s b s' c n) (hn : n = n') : SRun C E a s b s' c n' := hn ▸ h

theorem SRun.one {C : List Instr} {E : Env} {pc : Int} {s : MSt} {i : Instr}
    (hf : fetch C pc = some i) (hs : Safe E i s) :
    SRun C E pc s (stepI i pc s).1 (stepI i pc s).2.1 (stepI i pc s).2.2 (xLen i) := by
  have := SRun.step (E := E) hf rfl hs (.refl (pc := (stepI i pc s).1) (s := (stepI i pc s).2.1))
  rwa [Cost.add_zero, Nat.add_zero] at this

/-- **Guarded source runs are safe runs of the compiled image.** -/
theorem gsrun {E : Env} {s : Stmt} {st st' : MSt} {c : Cost Res} (h : GEval (SafeG E) s st st' c) :
    ∀ {C : List Instr} {pos : Int}, CodeAt C pos (compile s) →
      ∃ n, SRun C E pos st (pos + (compile s).length) st' c n := by
  induction h with
  | basic hg =>
    intro C pos hc
    exact ⟨_, (SRun.one hc.one hg).cast rfl (by simp [stepI, compile]) rfl⟩
  | seq _ _ ih1 ih2 =>
    intro C pos hc
    simp only [compile] at hc ⊢
    obtain ⟨n1, h1⟩ := ih1 hc.left
    obtain ⟨n2, h2⟩ := ih2 hc.right
    exact ⟨_, (h1.trans h2).cast rfl (by simp; omega) rfl⟩
  | @ifz_z r s t st st' c hz _ ih =>
    intro C pos hc
    simp only [compile] at hc ⊢
    have hb := SRun.one (E := E) (s := st) hc.left.left.left.one trivial
    simp only [stepI, hz, if_true] at hb
    obtain ⟨n, hs⟩ := ih hc.right
    refine ⟨_, (hb.trans (hs.cast ?_ rfl rfl)).cast rfl ?_ rfl⟩
    · simp; omega
    · simp; omega
  | @ifz_nz r s t st st' c hz _ ih =>
    intro C pos hc
    simp only [compile] at hc ⊢
    have hb := SRun.one (E := E) (s := st) hc.left.left.left.one trivial
    simp only [stepI, hz, if_false] at hb
    obtain ⟨n, ht⟩ := ih hc.left.left.right
    have hj := SRun.one (E := E) (s := st') hc.left.right.one trivial
    simp only [stepI] at hj
    refine ⟨_, ((hb.trans (ht.cast ?_ rfl rfl)).trans (hj.cast ?_ rfl rfl)).cast rfl ?_ rfl⟩
    · simp
    · simp; omega
    · simp; omega
  | @w_z r s st hz =>
    intro C pos hc
    simp only [compile] at hc ⊢
    have hb := SRun.one (E := E) (s := st) hc.left.left.one trivial
    simp only [stepI, hz, if_true] at hb
    exact ⟨_, hb.cast rfl (by simp; omega) rfl⟩
  | @w_nz r s st st1 st2 c1 c2 hz _ _ ih1 ih2 =>
    intro C pos hc
    have hc' := hc
    simp only [compile] at hc
    have hb := SRun.one (E := E) (s := st) hc.left.left.one trivial
    simp only [stepI, hz, if_false] at hb
    obtain ⟨n1, hs⟩ := ih1 hc.left.right
    have hj := SRun.one (E := E) (s := st1) hc.right.one trivial
    simp only [stepI] at hj
    obtain ⟨n2, hl⟩ := ih2 hc'
    refine ⟨_, (((hb.trans (hs.cast ?_ rfl rfl)).trans (hj.cast ?_ ?_ rfl)).trans hl).cast rfl rfl ?_⟩
    · simp
    · simp; omega
    · simp only [compile, List.length_append, List.length_singleton]; push_cast; omega
    · simp only [Cost.add_assoc]
  | skip =>
    intro C pos _
    exact ⟨0, SRun.refl.cast rfl (by simp [compile]) rfl⟩

/-! ## Exact x86 instruction counts

`xs s` is the number of x86 instructions the lowering emits for `compile s`. A
straight-line run retires exactly `xs s`; a loop with a straight body that runs
`k` iterations retires `k * (xs body + 3) + 2` (`test; jz` per check, `jmp` per
iteration), and `k` is fixed by the source cost. -/

def xs (s : Stmt) : Nat := ((compile s).map xLen).sum

theorem gsrun_straight {E : Env} {s : Stmt} {st st' : MSt} {c : Cost Res}
    (h : GEval (SafeG E) s st st' c) (hs : Straight s = true) :
    c = scost s ∧ ∀ {C : List Instr} {pos : Int}, CodeAt C pos (compile s) →
      SRun C E pos st (pos + (compile s).length) st' c (xs s) := by
  induction h with
  | basic hg =>
    refine ⟨rfl, fun hc => ?_⟩
    exact (SRun.one hc.one hg).cast rfl (by simp [stepI, compile]) rfl |>.ncast (by simp [xs, compile])
  | seq _ _ ih1 ih2 =>
    simp only [Straight, Bool.and_eq_true] at hs
    obtain ⟨e1, r1⟩ := ih1 hs.1; obtain ⟨e2, r2⟩ := ih2 hs.2
    refine ⟨by rw [e1, e2]; rfl, fun hc => ?_⟩
    simp only [compile] at hc
    exact ((r1 hc.left).trans (r2 hc.right)).cast rfl (by simp [compile]; omega) rfl
      |>.ncast (by simp [xs, compile])
  | ifz_z => simp [Straight] at hs
  | ifz_nz => simp [Straight] at hs
  | w_z => simp [Straight] at hs
  | w_nz => simp [Straight] at hs
  | skip => exact ⟨rfl, fun _ => (SRun.refl.cast rfl (by simp [compile]) rfl).ncast rfl⟩

theorem gsrun_while {E : Env} {r : Nat} {b : Stmt} (hb : Straight b = true) {st st' : MSt}
    {c : Cost Res} (h : GEval (SafeG E) (.whilenz r b) st st' c) :
    ∃ k, c = nsm k (brC + scost b + brC) + brC ∧ ∀ {C : List Instr} {pos : Int},
      CodeAt C pos (compile (.whilenz r b)) →
      SRun C E pos st (pos + (compile (.whilenz r b)).length) st' c (k * (xs b + 3) + 2) := by
  generalize hw : Stmt.whilenz r b = w at h
  induction h with
  | basic => cases hw
  | seq => cases hw
  | ifz_z => cases hw
  | ifz_nz => cases hw
  | skip => cases hw
  | @w_z r' s st hz =>
    cases hw
    refine ⟨0, by simp [nsm, Cost.zero_add], fun hc => ?_⟩
    simp only [compile] at hc ⊢
    have hb := SRun.one (E := E) (s := st) hc.left.left.one trivial
    simp only [stepI, hz, if_true] at hb
    exact (hb.cast rfl (by simp; omega) rfl).ncast (by simp [xLen])
  | @w_nz r' s st st1 st2 c1 c2 hz hbody _ _ ih2 =>
    cases hw
    obtain ⟨e1, rb⟩ := gsrun_straight hbody hb
    obtain ⟨k, ek, rl⟩ := ih2 rfl
    refine ⟨k + 1, by rw [ek, e1]; simp [nsm, Cost.add_assoc], fun hc => ?_⟩
    have hc' := hc
    simp only [compile] at hc
    have h1 := SRun.one (E := E) (s := st) hc.left.left.one trivial
    simp only [stepI, hz, if_false] at h1
    have hs := rb hc.left.right
    have hj := SRun.one (E := E) (s := st1) hc.right.one trivial
    simp only [stepI] at hj
    have hl := rl hc'
    refine ((((h1.trans (hs.cast ?_ rfl rfl)).trans (hj.cast ?_ ?_ rfl)).trans hl).cast rfl rfl
      ?_).ncast ?_
    · simp
    · simp; omega
    · simp only [compile, List.length_append, List.length_singleton]; push_cast; omega
    · simp only [Cost.add_assoc]
    · simp only [xLen, Nat.succ_mul]; omega

/-- A straight prelude followed by a loop with a straight body: the source cost
fixes the iteration count `k`, and the x86 run of `lowerA (compile s)` retires
exactly `xs p + k * (xs b + 3) + 2` instructions. -/
theorem x64_run_loop {E : Env} {p b : Stmt} {r : Nat} (hp : Straight p = true)
    (hb : Straight b = true) {P : List XInstr}
    (hP : lowerA (compile (.seq p (.whilenz r b))) = .ok P)
    {st st' : MSt} {c : Cost Res} (h : GEval (SafeG E) (.seq p (.whilenz r b)) st st' c) {t : XSt}
    (hR : Rel E st t) :
    ∃ k, c = scost p + (nsm k (brC + scost b + brC) + brC) ∧ ∃ t',
      XSteps P 0 t (start (compile (.seq p (.whilenz r b))) (compile (.seq p (.whilenz r b))).length)
        t' (xs p + (k * (xs b + 3) + 2)) ∧ Rel E st' t' ∧
      fetchX P (start (compile (.seq p (.whilenz r b))) (compile (.seq p (.whilenz r b))).length) =
        some .ret := by
  cases h with
  | seq h1 h2 =>
    obtain ⟨e1, r1⟩ := gsrun_straight h1 hp
    obtain ⟨k, ek, r2⟩ := gsrun_while hb h2
    have hc := codeAt_self (compile (.seq p (.whilenz r b)))
    simp only [compile] at hc
    have hs := (r1 hc.left).trans (r2 hc.right)
    obtain ⟨-, t', x, R, f⟩ := compile_correct hP (hs.cast (by omega) (by simp [compile]) rfl) hR
    exact ⟨k, by rw [e1, ek], t', x, R, f⟩

/-- **Source program to x86.** A guarded source run of `s`, from an Isa state
represented by the x86 state `t`, is an x86 run of `lowerA (compile s)` from 0 to
its final `ret`, ending in a state that represents the source result. -/
theorem x64_run {E : Env} {s : Stmt} {P : List XInstr} (hP : lowerA (compile s) = .ok P)
    {st st' : MSt} {c : Cost Res} (h : GEval (SafeG E) s st st' c) {t : XSt} (hR : Rel E st t) :
    ∃ n t', XSteps P 0 t (start (compile s) (compile s).length) t' n ∧ Rel E st' t' ∧
      fetchX P (start (compile s) (compile s).length) = some .ret := by
  obtain ⟨n, hs⟩ := gsrun h (codeAt_self _)
  obtain ⟨-, t', r, R, f⟩ := compile_correct hP (hs.cast (by omega) (by simp) rfl) hR
  exact ⟨n, t', r, R, f⟩

/-- **Byte program to x86 (G10 + G1).** For a byte program `p` that compiles to
the ISA (`raise p = some s`) and lowers to x86: one source run of `s` meeting
both the 64-bit store and the backend side conditions gives the byte run of `p`
(from any byte state representing the start), the ISA run of `bcompile p`, and
the x86 run, all representing the same result at the same source cost. -/
theorem bx64_correct {E : Env} {p : BStmt} {s : Stmt} (hp : raise p = some s) {P : List XInstr}
    (hP : lowerA (compile s) = .ok P) {st st' : MSt} {c : Cost Res}
    (h : GEval (fun b st => Fit64 b st ∧ SafeG E b st) s st st' c) {b : BSt} (hb : BRel st b)
    {t : XSt} (hR : Rel E st t) :
    bcompile p = some (compile s) ∧ (∃ b', BEval p b b' c ∧ BRel st' b') ∧
      Steps (compile s) 0 st (compile s).length st' c ∧
      ∃ n t', XSteps P 0 t (start (compile s) (compile s).length) t' n ∧ Rel E st' t' ∧
        fetchX P (start (compile s) (compile s).length) = some .ret :=
  let ⟨h1, h2, h3⟩ := bcompile_correct hp (h.mono fun _ _ x => x.1) hb
  ⟨h1, h2, h3, x64_run hP (h.mono fun _ _ x => x.2) hR⟩

/-! ## The G4 leaves -/

theorem frameZero8_lowers : ∃ P, lowerA (compile frameZeroW) = .ok P := ⟨_, rfl⟩
theorem bulkCopy8_lowers : ∃ P, lowerA (compile (gen Examples.bulkCopy)) = .ok P := ⟨_, rfl⟩

theorem win_succ {E : Env} {a : Nat} (h : Win E a) : a + 1 < W := by
  obtain ⟨_, h2, _⟩ := h; omega

/-- **`frameZero8` on x86.** For every Isa state `st` represented by the x86
state `t` whose 512 words from base `q = r0` are in the window: the x86 code of
`bcompile frameZero8` runs to its `ret` and the result represents the state in
which words `[q, q + 512)` are zero and all others unchanged. With any byte state
representing `st`, the byte program `frameZero8` reaches the matching byte
state at exactly 2566 instr / 0 loads / 512 stores / 1025 branches. -/
theorem frameZero8_x64 {E : Env} {P : List XInstr} (hP : lowerA (compile frameZeroW) = .ok P)
    (st : MSt) (hw : ∀ i, i < 512 → Win E (st.regs 0 + i)) {t : XSt} (hR : Rel E st t)
    {b : BSt} (hb : BRel st b) :
    ∃ st', (∀ a, st'.mem a = if st.regs 0 ≤ a ∧ a < st.regs 0 + 512 then 0 else st.mem a) ∧
      (∃ b', BEval frameZero8 b b' (mk 2566 0 512 1025 0) ∧ BRel st' b') ∧
      ∃ t', XSteps P 0 t (start (compile frameZeroW) (compile frameZeroW).length) t' 5639 ∧
        Rel E st' t' ∧
        fetchX P (start (compile frameZeroW) (compile frameZeroW).length) = some .ret := by
  obtain ⟨st', he, hm⟩ := zeroW_spec (fun b s => Fit64 b s ∧ SafeG E b s) 512 st
    (fun bb s hb hz => by
      simp only [zeroWBasics, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · obtain ⟨h17, h0⟩ := hz.2.2 rfl
        refine ⟨trivial, ?_⟩
        show s.regs 0 + s.regs 17 < W
        rw [h17, h0]; have := win_succ (hw 0 (by omega)); omega
      · obtain ⟨h17, h1, h2⟩ := hz.1 rfl
        refine ⟨by show s.regs 17 < 2 ^ 64; rw [h17]; decide, ?_⟩
        show Win E (s.regs 20)
        have := hw (s.regs 20 - st.regs 0) (by omega)
        rwa [show st.regs 0 + (s.regs 20 - st.regs 0) = s.regs 20 by omega] at this
      · obtain ⟨h16, h1, h2⟩ := hz.2.1 rfl
        refine ⟨trivial, ?_⟩
        show s.regs 20 + s.regs 16 < W
        have := hw (s.regs 20 - st.regs 0) (by omega)
        rw [show st.regs 0 + (s.regs 20 - st.regs 0) = s.regs 20 by omega] at this
        have := win_succ this; omega
      · exact ⟨trivial, trivial⟩)
  obtain ⟨-, ⟨b', e, r⟩, -, -⟩ := bx64_correct raise_frameZero8 hP he hb hR
  obtain ⟨k, ek, t', x, R, f⟩ := x64_run_loop (p := zeroWPrelude 512) (b := zeroWBody) rfl rfl hP
    (he.mono fun _ _ x => x.2) hR
  have hk : k = 512 := by
    have := congrArg (fun c => c.get .branch) ek
    simp [zeroWCost, nsm_get, scost, bcost, brC, mk, zeroWPrelude, zeroWBody] at this; omega
  subst hk
  exact ⟨st', hm, ⟨b', zeroWCost_eq 512 ▸ e, r⟩, t', x, R, f⟩

/-- `bulkCopy` with the backend side conditions: every touched word is in the
window and every word is below `2^64`, so every store is a 64-bit store.
The run is the one of `bulkCopy_spec`. -/
theorem bulkCopy_safe (E : Env) (st : MSt) (hdis : st.regs 1 + st.regs 2 ≤ st.regs 0 ∨
      st.regs 0 + st.regs 2 ≤ st.regs 1)
    (hw : ∀ i, i < st.regs 2 → Win E (st.regs 0 + i) ∧ Win E (st.regs 1 + i))
    (hr : ∀ r, r ≤ 2 → st.regs r < W) (hm64 : ∀ a, st.mem a < 2 ^ 64) :
    ∃ st', GEval (fun b s => Fit64 b s ∧ SafeG E b s) (gen Examples.bulkCopy) st st' (Examples.bulkCost (st.regs 2)) ∧
      ∀ j, st'.mem j = if st.regs 0 ≤ j ∧ j < st.regs 0 + st.regs 2
        then st.mem (st.regs 1 + (j - st.regs 0)) else st.mem j := by
  generalize hn : st.regs 2 = n at hdis hw ⊢
  generalize hd : st.regs 0 = dst at hdis hw ⊢
  generalize hs : st.regs 1 = src at hdis hw ⊢
  have h0r := hr 0 (by omega); have h1r := hr 1 (by omega); have h2r := hr 2 (by omega)
  have hp := gstraight (g := fun b s => Fit64 b s ∧ SafeG E b s) Examples.prelude st (by
    simp [GOk, Examples.prelude, srun, execB, upd, SafeG, Safe, Fit64]; omega)
  have h0 : Examples.Inv st.mem dst src n n (srun Examples.prelude st) := by
    simp only [Examples.Inv, srun, Examples.prelude, execB, upd]
    refine ⟨Nat.le_refl _, by simp, by simp [hn], by simp [hd], by simp [hs], ?_⟩
    intro j; simp; intro _ _; omega
  obtain ⟨st', hev, hinv⟩ := gwhile_exact (g := fun b s => Fit64 b s ∧ SafeG E b s) (r := 18) (body := Examples.body)
    (c := scost Examples.body) (Examples.Inv st.mem dst src n)
    (fun st h => by obtain ⟨_, _, h18, _⟩ := h; exact h18)
    (fun k st1 h => by
      obtain ⟨hnz, hi⟩ := Examples.body_step st.mem dst src n k st1 hdis h
      obtain ⟨hk, h16, h18, h19, h20, hc⟩ := h
      have hb : ∀ j, st1.mem j < 2 ^ 64 := fun j => by
        rw [hc j]; split <;> apply hm64
      obtain ⟨wd, ws⟩ := hw (n - (k + 1)) (by omega)
      refine ⟨hnz, _, gstraight _ _ ?_, hi⟩
      simp only [GOk, Examples.body, srun, execB, upd, SafeG, Safe, Fit64]
      simp [h16, h19, h20]
      exact ⟨⟨⟨ws, hb _, wd⟩, win_succ wd⟩, win_succ ws⟩) n _ h0
  refine ⟨st', ?_, ?_⟩
  · rw [Examples.bulkCopy_code]; exact .seq hp hev
  · intro j; have := hinv.2.2.2.2.2 j; simpa using this

/-- **`bulkCopy8` on x86.** For every Isa state represented by `t` with disjoint
buffers whose words are in the window: the x86 code of `bcompile bulkCopy8` runs
to its `ret` and represents the copied state; with any well-formed byte state
representing `st`, `bulkCopy8` reaches the matching byte state at exactly
`bulkCost n`. -/
theorem bulkCopy8_x64 {E : Env} {P : List XInstr}
    (hP : lowerA (compile (gen Examples.bulkCopy)) = .ok P) (st : MSt)
    (hdis : st.regs 1 + st.regs 2 ≤ st.regs 0 ∨ st.regs 0 + st.regs 2 ≤ st.regs 1)
    (hw : ∀ i, i < st.regs 2 → Win E (st.regs 0 + i) ∧ Win E (st.regs 1 + i))
    {t : XSt} (hR : Rel E st t) {b : BSt} (hb : BRel st b) :
    ∃ st', (∀ j, st'.mem j = if st.regs 0 ≤ j ∧ j < st.regs 0 + st.regs 2
        then st.mem (st.regs 1 + (j - st.regs 0)) else st.mem j) ∧
      (∃ b', BEval bulkCopy8 b b' (Examples.bulkCost (st.regs 2)) ∧ BRel st' b') ∧
      ∃ t', XSteps P 0 t (start (compile (gen Examples.bulkCopy))
          (compile (gen Examples.bulkCopy)).length) t' (14 * st.regs 2 + 7) ∧ Rel E st' t' ∧
        fetchX P (start (compile (gen Examples.bulkCopy))
          (compile (gen Examples.bulkCopy)).length) = some .ret := by
  have hr : ∀ r, r ≤ 2 → st.regs r < W := fun r hr => by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
      exact hR.word _ _ rfl
  -- Copied values are words of a `BRel` state, hence below `2^64`.
  have hm64 : ∀ a, st.mem a < 2 ^ 64 := fun a => by
    rw [← hb.2.2 a]; exact rdLE_lt 8 _ _
  obtain ⟨st', hboth, hm⟩ := bulkCopy_safe E st hdis hw hr hm64
  obtain ⟨-, ⟨b', e, r⟩, -, -⟩ := bx64_correct raise_bulkCopy8 hP hboth hb hR
  rw [Examples.bulkCopy_code] at hP hboth ⊢
  obtain ⟨k, ek, t', x, R, f⟩ := x64_run_loop rfl rfl hP (hboth.mono fun _ _ x => x.2) hR
  have hk : k = st.regs 2 := by
    have := congrArg (fun c => c.get .branch) ek
    simp [Examples.bulkCost, Examples.iterC, nsm_get, scost, bcost, brC, mk, Examples.prelude,
      Examples.body] at this; omega
  subst hk
  have e1 : xs Examples.prelude = 5 := rfl
  have e2 : xs Examples.body = 11 := rfl
  rw [e1, e2] at x
  exact ⟨st', hm, ⟨b', e, r⟩, t', by rw [show 14 * st.regs 2 + 7 = 5 + (st.regs 2 * (11 + 3) + 2) by omega]; exact x, R, f⟩


/-! ## A sub-word leaf: 8/16/32-bit descriptor fields

`descW` (byte address `p = r0`, 8-aligned, value `v = r1`): stores `v` as a byte at
`p`, a 16-bit field at `p + 2`, a 32-bit field at `p + 4`, then copies the dword at
`p` to `p + 8` and the 16-bit word at `p + 4` to `p + 12`. Every access is a
sub-word `ldw`/`stw`, so it exercises the whole sub-word path: byte lowering,
ISA, and x86 (`movzx`, `mov r32`, `mov m8/m16/m32`). -/

def descW : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq
    (.basic (.stw .b1 0 1))
    (.basic (.li 16 2))) (.basic (.add 17 0 16))) (.basic (.stw .b2 17 1)))
    (.basic (.li 16 4))) (.basic (.add 18 0 16))) (.basic (.stw .b4 18 1)))
    (.basic (.ldw .b4 19 0)))
    (.basic (.li 16 8))) (.basic (.add 20 0 16))) (.basic (.stw .b4 20 19)))
    (.basic (.ldw .b2 21 18)))
    (.basic (.li 16 12))) (.basic (.add 17 0 16))) (.basic (.stw .b2 17 21))

def descB : BStmt := (lower descW).getD (.basic .fence)
theorem raise_descB : raise descB = some descW := rfl
theorem descW_straight : Straight descW = true := rfl
theorem xs_descW : xs descW = 22 := rfl
theorem descW_lowers : ∃ P, lowerA (compile descW) = .ok P := ⟨_, rfl⟩

theorem descW_guard (E : Env) (st : MSt) (hp : st.regs 0 % 8 = 0) (hg : E.gp % 8 = 0)
    (hw : Win E (st.regs 0 / 8) ∧ Win E (st.regs 0 / 8 + 1)) (hpw : st.regs 0 + 16 ≤ W) :
    GOk (fun b s => Fit64 b s ∧ SafeG E b s) descW st := by
  have e2 : (st.regs 0 + 2) / 8 = st.regs 0 / 8 := by omega
  have e4 : (st.regs 0 + 4) / 8 = st.regs 0 / 8 := by omega
  have e8 : (st.regs 0 + 8) / 8 = st.regs 0 / 8 + 1 := by omega
  have e12 : (st.regs 0 + 12) / 8 = st.regs 0 / 8 + 1 := by omega
  simp [GOk, descW, srun, execB, upd, Fit64, SafeG, Safe, SubWin, SW.bytes, e2, e4, e8, e12, hw, hg]
  omega

/-- **`descW` on x86.** For every Isa state with an 8-aligned byte address `p` whose
two words are in the window: with any byte state representing `st`, the lowered
byte program `descB` reaches a byte state representing `srun descW st`; the x86
code of `compile descW` runs to its `ret` in exactly 22 instructions and represents
the same result. -/
theorem descW_x64 {E : Env} {P : List XInstr} (hP : lowerA (compile descW) = .ok P) (st : MSt)
    (hp : st.regs 0 % 8 = 0) (hg : E.gp % 8 = 0)
    (hw : Win E (st.regs 0 / 8) ∧ Win E (st.regs 0 / 8 + 1)) (hpw : st.regs 0 + 16 ≤ W)
    {t : XSt} (hR : Rel E st t) {b : BSt} (hb : BRel st b) :
    (∃ b', BEval descB b b' (scost descW) ∧ BRel (srun descW st) b') ∧
    ∃ t', XSteps P 0 t (start (compile descW) (compile descW).length) t' 22 ∧
      Rel E (srun descW st) t' ∧
      fetchX P (start (compile descW) (compile descW).length) = some .ret := by
  have hG := gstraight _ _ (descW_guard E st hp hg hw hpw)
  obtain ⟨-, hb', -⟩ := bcompile_correct raise_descB (hG.mono fun _ _ x => x.1) hb
  obtain ⟨-, r⟩ := gsrun_straight (hG.mono fun _ _ x => x.2) descW_straight
  obtain ⟨-, t', x, R, f⟩ := compile_correct hP ((r (codeAt_self _)).cast (by omega) (by simp) rfl) hR
  exact ⟨hb', t', xs_descW ▸ x, R, f⟩

end FormLang.Backend.X64
