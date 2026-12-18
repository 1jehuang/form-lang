import FormLang.Stage2.SpanGuard

/-!
# Checked text-to-word compiler

The frontend and span guard run before stage 1. Success publishes the exclusive
output end, even for an empty image. A trailing token clears the cursor instead.
These execution results are about Form statements and their fetched images,
independently of how the compiler is staged.
-/

set_option linter.deprecated false

namespace FormLang.Stage2
open Isa SelfHost SelfHost.Stage1 Front

/-- Word holding the end pointer of the output (`OUT + image length`). -/
def LENW : Nat := OUT - 1

/-- Store the stage-1 output pointer (register 9) at `LENW`. -/
def recordLen : Stmt := .seq (.basic (.li 5 LENW)) (.basic (.st 5 9))

/-- Clear the cursor on rejection so stale output cannot be accepted. -/
def SysCompiler.failureStmt : Stmt :=
  .seq (.basic (.li 5 (OUT - 1))) (.seq (.basic (.li 9 0)) (.basic (.st 5 9)))

/-- **The seed**: the full text-to-image build path as one program. -/
def pipeline : Stmt := .seq (.seq front SysValidate.guardStmt)
  (.ifz 23 (.seq stage1 recordLen) SysCompiler.failureStmt)

/-- The native guard branches to code generation or the failure cursor store. -/
theorem pipeline_code : pipeline = .seq (.seq front SysValidate.guardStmt)
    (.ifz 23 (.seq stage1 recordLen) SysCompiler.failureStmt) := rfl

theorem pipeline_correct (cs : List Nat) (s : Stmt) (hparse : parse cs = some s)
    (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt) (hin : At st.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) :
    ∃ st' c, Eval (.seq front stage1) st st' c ∧ At st'.mem OUT (assemble (compile s)) :=
  front_then_compile stage1_spec cs s hparse hz st hin hlen

/- Stage1.stage1_spec forgets register 9. Reuse the verified loop step and
initialization argument, retaining both conjuncts of Good at loop exit. -/
private theorem loop_with_length {c : Ctx} {n : Nat} {st : MSt} (hi : Inv c n st) :
    Runs (.whilenz 19 mainBody) st fun out =>
      At out.mem OUT c.tot ∧ out.regs 9 = OUT + c.tot.length := by
  refine Runs.loop (Inv c) _ ?_ (fun _ _ h => main_step h) n st hi
  rintro n st ⟨W, done, -, hg, -, he, e19⟩ h0
  cases W with
  | cons => simp at e19; omega
  | nil =>
    simp at he
    rw [← he]
    exact ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.1⟩

theorem stage1_with_length (s : Stmt) (st : MSt) (hin : At st.mem IN (ser s)) :
    Runs stage1 st fun out => At out.mem OUT (assemble (compile s)) ∧
      out.regs 9 = OUT + (assemble (compile s)).length := by
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply scan_spec s
  · lsimp; exact hin
  intro st1 h1 h2 hm1 _
  simp only [lrun, execB, li, upd_apply, ↓reduceIte] at h1
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply copy_spec (ser s)
  · lsimp; rw [hm1]; exact hin
  · lsimp; omega
  · lsimp; omega
  intro st2 _ h9 hat hm2 hR2
  simp only [lrun, execB, li, addI, subI, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at h9 hat hm2
  have e20 := hR2 20 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [lrun, execB, li, addI, subI, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at e20
  rw [h1, h2] at e20 h9 hat hm2
  apply Runs.seq; apply Runs.lf rfl
  apply loop_with_length (c := ⟨st2.mem, IN + (ser s).length + OUT + 4 * (compile s).length,
    IN + (ser s).length + OUT + 4 * (compile s).length + (ser s).length,
    assemble (compile s)⟩) (n := sz s)
  refine ⟨[.comp (IN + (ser s).length + OUT + 4 * (compile s).length) s], [], by simp [wtW, Item.wt],
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by simp [Item.out], ?_⟩
  all_goals try dsimp only
  · lsimp; omega
  · lsimp; simp only [List.length_cons, List.length_nil]; omega
  · simp only [stk_cons, stk_nil, List.nil_append, Item.enc, At_cons, At_nil, and_true]
    lsimp; ifs; simp; omega
  · intro x hx1 hx2
    lsimp; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · lsimp; simp only [List.length_nil]; omega
  · simp [At]
  · rw [assemble_length]; omega
  · omega
  · simp
  · intro a s2 h
    simp only [List.mem_singleton, Item.comp.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    dsimp only
    exact ⟨At_eq hat (by omega), by omega, by omega⟩
  · lsimp; simp only [List.length_cons, List.length_nil]; omega

/-- Text through the final host-visible end-pointer store, in Form semantics. -/
theorem pipeline_with_length (cs : List Nat) (s : Stmt) (hp : parse cs = some s)
    (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt) (hin : At st.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) :
    Runs pipeline st fun out => At out.mem OUT (assemble (compile s)) ∧
      out.mem LENW = OUT + (assemble (compile s)).length := by
  rw [pipeline_code]
  obtain ⟨mid, _, ef, hstatus, h⟩ := SysValidate.checkedFrontendStmt_accept cs s hp hz st hin hlen
  obtain ⟨last, _, es, ha, hr⟩ := stage1_with_length s mid h
  obtain ⟨_, el⟩ := lrun_runs recordLen rfl last
  refine ⟨_, _, .seq ef (.ifz_z hstatus (.seq es el)), ?_, ?_⟩
  · intro i hi
    have hne : OUT + i ≠ LENW := by unfold LENW OUT; omega
    simpa [recordLen, lrun, execB, upd_apply, hne] using ha i hi
  · simp [recordLen, lrun, execB, upd_apply, hr]

/-- Any first statement followed by extra tokens clears the end pointer.
This covers arbitrary malformed tails, not just a second valid statement. -/
theorem pipeline_reject_suffix {cs : List Nat} {s : Stmt} {rest : List Tok}
    (hp : parseN (lex cs).length (lex cs) = some (s, rest)) (hne : rest ≠ [])
    (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt) (hin : At st.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) :
    Runs pipeline st fun out => out.mem LENW = 0 := by
  rw [pipeline_code]
  obtain ⟨mid, _, ev, status⟩ := SysValidate.checkedFrontendStmt_reject_suffix hp hne hz st hin hlen
  obtain ⟨_, failure⟩ := lrun_runs SysCompiler.failureStmt rfl mid
  exact ⟨_, _, .seq ev (.ifz_nz status failure), by
    simp [SysCompiler.failureStmt, lrun, execB, upd_apply, LENW]⟩

/-- Concrete regression for `F F`. -/
theorem pipeline_reject_trailing (st : MSt)
    (hin : At st.mem TXT (Validation.malformed ++ [0])) :
    Runs pipeline st fun out => out.mem LENW = 0 :=
  pipeline_reject_suffix (s := .basic .fence) (rest := [.kw .F])
    rfl (by decide) (by decide) st hin (by decide)

/-- Whenever the prefix parser finds a statement, the fetched Form image
agrees with the all-input parser, including the failure sentinel. This does
not cover malformed prefixes where `parseN` itself fails. -/
theorem pipeline_prefix_agreement {cs : List Nat} {s : Stmt} {rest : List Tok}
    (hp : parseN (lex cs).length (lex cs) = some (s, rest))
    (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt) (hin : At st.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) :
    ∃ out cost,
      StepsF (fetchW (loadImg st.mem OUT (assemble (compile pipeline))) OUT (compile pipeline).length)
        0 st (compile pipeline).length out cost ∧
      match parse cs with
      | none => out.mem LENW = 0
      | some p => At out.mem OUT (assemble (compile p)) ∧
          out.mem LENW = OUT + (assemble (compile p)).length := by
  cases rest with
  | nil =>
    have hs : parse cs = some s := by simp [parse, hp]
    rw [hs]
    obtain ⟨out, _, ev, post⟩ := pipeline_with_length cs s hs hz st hin hlen
    exact ⟨out, _, source_to_binary ev OUT, post⟩
  | cons t ts =>
    have hs : parse cs = none := by simp [parse, hp]
    rw [hs]
    obtain ⟨out, _, ev, post⟩ := pipeline_reject_suffix hp (by simp) hz st hin hlen
    exact ⟨out, _, source_to_binary ev OUT, post⟩

theorem load_at {m : Nat → Nat} {base : Nat} {xs : List Nat} (h : At m base xs) :
    loadImg m base xs = m := by
  funext a
  unfold loadImg
  split
  · next ha =>
      have hi : a - base < xs.length := by omega
      rw [getElem!_pos xs _ hi]
      simpa only [Nat.add_sub_of_le ha.1] using (h _ hi).symm
  · rfl

end FormLang.Stage2
