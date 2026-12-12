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
* `frameZero8_x64`, `bulkCopy8_x64`: the two G4 leaves, for every input meeting
  the stated window preconditions. `frameZero8_lowers`, `bulkCopy8_lowers`: the
  lowerings succeed (checked by evaluation, no `native_decide`).

Retired x86 instruction counts are exact per run (`n` is the sum of `xLen` over
the executed Isa instructions) but are not given in closed form here.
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
      ∃ n t', XSteps P 0 t (start (compile frameZeroW) (compile frameZeroW).length) t' n ∧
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
  obtain ⟨-, ⟨b', e, r⟩, -, x⟩ := bx64_correct raise_frameZero8 hP he hb hR
  exact ⟨st', hm, ⟨b', zeroWCost_eq 512 ▸ e, r⟩, x⟩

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
      ∃ n t', XSteps P 0 t (start (compile (gen Examples.bulkCopy))
          (compile (gen Examples.bulkCopy)).length) t' n ∧ Rel E st' t' ∧
        fetchX P (start (compile (gen Examples.bulkCopy))
          (compile (gen Examples.bulkCopy)).length) = some .ret := by
  have hr : ∀ r, r ≤ 2 → st.regs r < W := fun r hr => by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
      exact hR.word _ _ rfl
  -- Copied values are words of a `BRel` state, hence below `2^64`.
  have hm64 : ∀ a, st.mem a < 2 ^ 64 := fun a => by
    rw [← hb.2.2 a]; exact rdLE_lt 8 _ _
  obtain ⟨st', hboth, hm⟩ := bulkCopy_safe E st hdis hw hr hm64
  obtain ⟨-, ⟨b', e, r⟩, -, x⟩ := bx64_correct raise_bulkCopy8 hP hboth hb hR
  exact ⟨st', hm, ⟨b', e, r⟩, x⟩

end FormLang.Backend.X64
