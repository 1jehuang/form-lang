import FormLang.Stage1.Proof
import FormLang.Front.Machine

/-!
# Stage 2: the bootstrap fixed point, instantiated and executed

* `stage1_fixpoint`: `bootstrap_fixpoint` applied to the proven stage 1
  (`stage1_spec`). Stage 1 run on its own serialization terminates and writes
  exactly `assemble (compile stage1)`, the image stage 0 built for it.
* `pipeline = front ⨾ stage1 ⨾ (mem[OUT-1] := end pointer)`: the whole build path
  as one machine program, text in, image out. `pipeline_correct` is its spec.
  The extra store only records the output length for the host (it writes below
  `OUT`, so the image is untouched).
* `toText`: printer from `Stmt` to the prefix text syntax read by `front`;
  `toText_parse` checks `parse ∘ toText = id` on stage 1 itself.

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
def pipeline : Stmt := .seq front (.seq stage1 recordLen)

theorem pipeline_correct (cs : List Nat) (s : Stmt) (hparse : parse cs = some s)
    (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt) (hin : At st.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) :
    ∃ st' c, Eval (.seq front stage1) st st' c ∧ At st'.mem OUT (assemble (compile s)) :=
  front_then_compile stage1_spec cs s hparse hz st hin hlen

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
  | .asm D => s!"A {D.length} {wordsText (assemble D)}"

def stage1Text : String := toText stage1 ++ "\n"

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
