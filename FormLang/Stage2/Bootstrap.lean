import FormLang.Stage1.Proof
import FormLang.Front.Machine
import FormLang.Stage2.SysCompiler

/-!
# Stage 2: the bootstrap fixed point, instantiated and executed

* `stage1_fixpoint`: `bootstrap_fixpoint` applied to the proven stage 1
  (`stage1_spec`). Stage 1 run on its own serialization terminates and writes
  exactly `assemble (compile stage1)`, the image stage 0 built for it.
* `pipeline = front ⨾ stage1 ⨾ (mem[OUT-1] := end pointer)`: the whole build path
  as one machine program, text in, image out. `pipeline_correct` covers the
  prefix, `pipeline_with_length` the full Form program.
  The extra store only records the output length for the host (it writes below
  `OUT`, so the image is untouched).
* `two_generations`: the next machine fetches from the first one's output.
* `toText_ok` checks the serialized parse result on stage 1 by evaluation.

The executable `bootstrap` (`Stage2/Main.lean`) writes the seed (`pipeline`
lowered to RV64), the stage-1 source text and the expected image, and runs the
`exec` interpreter check; `scripts/bootstrap.sh` does the QEMU run.
-/

set_option linter.deprecated false

namespace FormLang.Stage2
open Isa SelfHost SelfHost.Stage1 Front

/-- **Bootstrap fixed point for the real stage 1.** -/
theorem stage1_fixpoint (st : MSt) (hin : At st.mem IN (ser stage1)) :
    ∃ st' c, Eval stage1 st st' c ∧ At st'.mem OUT (assemble (compile stage1)) :=
  bootstrap_fixpoint stage1_spec st hin

/-- Word holding the end pointer of the output (`OUT + image length`). -/
def LENW : Nat := OUT - 1

/-- Store the stage-1 output pointer (register 9) at `LENW`. -/
def recordLen : Stmt := .seq (.basic (.li 5 LENW)) (.basic (.st 5 9))

/-- **The seed**: the full text-to-image build path as one program. -/
def pipeline : Stmt := Sys.gen SysCompiler.compiler

/-- The native guard branches to code generation or the failure cursor store. -/
theorem pipeline_code : pipeline = .seq (.seq front SysValidate.guardStmt)
    (.ifz 23 (.seq stage1 recordLen) SysCompiler.failureStmt) :=
  SysCompiler.compiler_gen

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
  obtain ⟨mid, _, ef, hstatus, h⟩ := SysValidate.checkedFrontend_accept cs s hp hz st hin hlen
  rw [SysValidate.checkedFrontend_gen] at ef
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
  obtain ⟨mid, _, ev, status⟩ := SysValidate.checkedFrontend_reject_suffix hp hne hz st hin hlen
  rw [SysValidate.checkedFrontend_gen] at ev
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

/-- Fetch directly from a previous generation's output, with fresh data memory.
No source compiler or reloaded reference image supplies the instructions. -/
theorem image_rebuild (code : Nat → Nat) (hc : At code OUT (assemble (compile stage1)))
    (st : MSt) (hin : At st.mem IN (ser stage1)) :
    ∃ out cost, StepsF (fetchW code OUT (compile stage1).length)
      0 st (compile stage1).length out cost ∧ At out.mem OUT (assemble (compile stage1)) ∧
      out.regs 9 = OUT + (assemble (compile stage1)).length := by
  have loaded := load_at hc
  obtain ⟨out, cost, ev, post⟩ := stage1_with_length stage1 st hin
  refine ⟨out, cost, StepsF.of_steps ?_ (compile_run ev), post⟩
  intro pc
  simpa only [loaded] using fetchW_load code OUT (compile stage1) pc

/-- Two generations on Form machines. The second fetches the first's output
directly. The input adapter supplies the same program in serialized form. -/
theorem two_generations (cs : List Nat) (hp : parse cs = some stage1)
    (hz : ∀ c ∈ cs, c ≠ 0) (seed fresh : MSt) (ht : At seed.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) (hs : At fresh.mem IN (ser stage1)) :
    ∃ second third c₂ c₃,
      StepsF (fetchW (loadImg seed.mem OUT (assemble (compile pipeline))) OUT (compile pipeline).length)
        0 seed (compile pipeline).length second c₂ ∧
      StepsF (fetchW second.mem OUT (compile stage1).length)
        0 fresh (compile stage1).length third c₃ ∧
      second.mem LENW = OUT + (assemble (compile stage1)).length ∧
      third.regs 9 = second.mem LENW ∧
      ∀ i, i < (assemble (compile stage1)).length → third.mem (OUT + i) = second.mem (OUT + i) := by
  obtain ⟨second, _, ev, h₂, len₂⟩ := pipeline_with_length cs stage1 hp hz seed ht hlen
  obtain ⟨third, _, run, h₃, len₃⟩ := image_rebuild second.mem h₂ fresh hs
  exact ⟨second, third, _, _, source_to_binary ev OUT, run, len₂, len₃.trans len₂.symm,
    fun i hi => (h₃ i hi).trans (h₂ i hi).symm⟩

/-- The full compiler, including the text frontend, runs from its own emitted
image. Both input memories contain raw text, not host-serialized trees. -/
theorem text_fixed_point (cs : List Nat) (hp : parse cs = some pipeline)
    (hz : ∀ c ∈ cs, c ≠ 0) (hlen : TXT + cs.length < IN) (seed fresh : MSt)
    (ht : At seed.mem TXT (cs ++ [0])) (ht' : At fresh.mem TXT (cs ++ [0])) :
    ∃ second third c₂ c₃,
      StepsF (fetchW (loadImg seed.mem OUT (assemble (compile pipeline))) OUT (compile pipeline).length)
        0 seed (compile pipeline).length second c₂ ∧
      StepsF (fetchW second.mem OUT (compile pipeline).length)
        0 fresh (compile pipeline).length third c₃ ∧
      second.mem LENW = OUT + (assemble (compile pipeline)).length ∧
      third.mem LENW = second.mem LENW ∧
      ∀ i, i < (assemble (compile pipeline)).length → third.mem (OUT + i) = second.mem (OUT + i) := by
  obtain ⟨second, _, ev, h₂, len₂⟩ := pipeline_with_length cs pipeline hp hz seed ht hlen
  obtain ⟨third, _, ev', h₃, len₃⟩ := pipeline_with_length cs pipeline hp hz fresh ht' hlen
  have loaded := load_at h₂
  refine ⟨second, third, _, _, source_to_binary ev OUT, StepsF.of_steps ?_ (compile_run ev'),
    len₂, len₃.trans len₂.symm, fun i hi => (h₃ i hi).trans (h₂ i hi).symm⟩
  intro pc
  simpa only [loaded] using fetchW_load second.mem OUT (compile pipeline) pc

/-! ## Printer -/

def wordsText (ws : List Nat) : String := " ".intercalate (ws.map toString)

def basicText : Basic → String
  | .li d n => s!"L {d} {n}"
  | .add d a b => s!"P {d} {a} {b}"
  | .sub d a b => s!"M {d} {a} {b}"
  | .ld d a => s!"R {d} {a}"
  | .st a v => s!"T {a} {v}"
  | .fence => "F"
  | .ldw k d a => s!"RW{k.bytes} {d} {a}"
  | .stw k a v => s!"TW{k.bytes} {a} {v}"

def toText : Stmt → String
  | .basic b => basicText b
  | .seq s t => s!"S\n{toText s}\n{toText t}"
  | .ifz r s t => s!"I {r}\n{toText s}\n{toText t}"
  | .whilenz r s => s!"W {r}\n{toText s}"
  | .asm [] => "A 0"
  | .asm D => s!"A {D.length} {wordsText (assemble D)}"

def stage1Text : String := toText stage1 ++ "\n"
def pipelineText : String := toText pipeline ++ "\n"

/-- The printed stage 1 parses back to stage 1 (checked by evaluation). -/
def toText_ok : Bool := (parseString stage1Text).map ser == some (ser stage1)

/-! ## Interpreter check -/

/-- Memory holding `xs` at `a` over zero. -/
def memAt (a : Nat) (xs : Array Nat) : Nat → Nat :=
  fun i => if a ≤ i ∧ i < a + xs.size then xs[i - a]! else 0

/-- Run stage 1 on its own serialization with the sound interpreter `exec`
(whose results are `Eval` runs) and return the words at `OUT`. -/
def selfRun (fuel : Nat) : Option (List Nat) :=
  let st0 : MSt := ⟨fun _ => 0, memAt IN (ser stage1).toArray⟩
  (exec fuel stage1 st0).map fun (st, _) =>
    (List.range (assemble (compile stage1)).length).map fun i => st.mem (OUT + i)

end FormLang.Stage2
