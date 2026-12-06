import FormLang.Surface
import FormLang.Tactics

/-! A leaf starts with initialized RDI and RSI and an unspecified RAX. `none`
tracks a register not defined by this invocation, not a special machine word.
RET publishes the resulting optional word to the caller. The metric counts
executed register-compute instructions, not RET, code size, or physical cycles.
Only this straight-line x86-64 fragment is encoded. The lower bound even allows
arbitrary FormLang control flow between calls to leaves in the fragment. -/
namespace FormLang.StrictX86Sum

inductive Insn where
  | movRaxRdi | addRaxRsi | leaRaxRdiRsi
  deriving DecidableEq

namespace Insn

def encode : Insn → List UInt8
  | .movRaxRdi => [0x48, 0x89, 0xf8]
  | .addRaxRsi => [0x48, 0x01, 0xf0]
  | .leaRaxRdiRsi => [0x48, 0x8d, 0x04, 0x37]

def eval (rdi rsi : UInt64) (rax : Option UInt64) : Insn → Option UInt64
  | .movRaxRdi => some rdi
  | .addRaxRsi => rax.map (· + rsi)
  | .leaRaxRdiRsi => some (rdi + rsi)
end Insn

/-- A leaf has an implicit, mandatory near RET. -/
structure Leaf where
  code : List Insn

def Leaf.encode (l : Leaf) : List UInt8 := l.code.flatMap Insn.encode ++ [0xc3]

structure State where
  rdi : UInt64
  rsi : UInt64
  returns : List (Option UInt64)

def tally (n : Nat) : Cost Unit := ⟨fun _ => n⟩

def step (l : Leaf) (s : State) : State × Cost Unit :=
  let rax := l.code.foldl (Insn.eval s.rdi s.rsi) none
  ({s with returns := rax :: s.returns}, tally l.code.length)

abbrev machine : Iface Unit := ⟨Leaf, State, step⟩

def spec (s t : State) : Prop :=
  t = {s with returns := some (s.rdi + s.rsi) :: s.returns}

def leaf : Leaf := ⟨[.leaRaxRdiRsi]⟩
def body : Prog machine.Op machine.St := .op leaf
def certifiedBytes : List UInt8 := leaf.encode

private def definedReturns (s : State) := (s.returns.filter Option.isSome).length

private theorem step_bound (l : Leaf) (s : State) :
    definedReturns (step l s).1 ≤ definedReturns s + (step l s).2.get () := by
  obtain ⟨_ | ⟨i, is⟩⟩ := l
  · simp [definedReturns, step, tally]
  · simp only [definedReturns, step, List.filter_cons, tally, List.length_cons]
    split <;> simp <;> omega

theorem lower : LowerBound machine spec (fun _ => tally 1) := by
  intro q h s r
  have hp := potential_bound step definedReturns () step_bound q s
  change definedReturns (post machine q s) ≤ definedReturns s + (cost machine q s).get () at hp
  rw [show post machine q s = _ from h s] at hp
  simp [definedReturns] at hp
  cases r
  change 1 ≤ (cost machine q s).get ()
  omega

def sumFn : FnEvidence machine where
  body := body
  spec := spec
  costFn := fun _ => tally 1
  lowerBound := fun _ => tally 1
  spec_ok := fun _ => rfl
  cost_exact := fun _ => rfl
  lb_valid := lower

def checked : Fn machine .full where
  toFnEvidence := sumFn
  certificate := fun _ _ => rfl

/-- A functionally equivalent MOV + ADD is rejected by the optimality
requirement, not by the behavior contract. -/
def slower : Prog machine.Op machine.St := .op ⟨[.movRaxRdi, .addRaxRsi]⟩

theorem slower_correct : Meets machine spec slower := fun _ => rfl

theorem slower_not_optimal : ¬ Optimal machine spec slower := by
  intro h
  have impossible := h.2 checked.body checked.spec_ok ⟨0, 0, []⟩ ()
  exact (by decide : ¬ (2 ≤ 1)) impossible

example : certifiedBytes = [0x48, 0x8d, 0x04, 0x37, 0xc3] := rfl
example : ¬ Meets machine spec (.op ⟨[]⟩) := by
  intro h
  have := h ⟨0, 0, []⟩
  have he := congrArg State.returns this
  change [none] = [some 0] at he
  contradiction
example : ¬ Meets machine spec (.op ⟨[.movRaxRdi]⟩) := by
  intro h
  have := h ⟨0, 1, []⟩
  have he := congrArg State.returns this
  change [some 0] = [some 1] at he
  exact (by decide : ¬ ([some (0 : UInt64)] = [some 1])) he

end FormLang.StrictX86Sum
