import FormLang.Stage2.Pipeline
import FormLang.Stage2.SysCompiler

/-!
# Stage 2: the bootstrap fixed point, instantiated and executed

* `stage1_fixpoint`: `bootstrap_fixpoint` applied to the proven stage 1
  (`stage1_spec`). Stage 1 run on its own serialization terminates and writes
  exactly `assemble (compile stage1)`, the image stage 0 built for it.
* `pipeline_gen`: the checked text-to-image program proved in `Pipeline` is
  exactly the statement emitted by the Sys compiler generator.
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

/-- The staged compiler emits exactly the checked seed, including both cursor stores. -/
theorem pipeline_gen : pipeline = Sys.gen SysCompiler.compiler :=
  SysCompiler.compiler_gen.symm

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
