import FormLang.Surface
import FormLang.Tactics

namespace FormLang.X86SliceSumFn

/- A restricted decoder, not an x86 emulator. Its only accepted CFG is the
   scalar loop in leaf.S. The short jumps have targets 7+12=19 (ret) and
   19-12=7 (load). Assumptions: SysV argument registers, nonfaulting valid
   slice of u64s with representable length and a valid return address. `pos`
   is the lifted pointer in words (RDI advances by 8 bytes per word), `rest`
   represents memory at RDI for RSI words. Flags and caller-clobbered state
   other than the displayed register effects are not exposed. -/
inductive Kernel where | scalar deriving DecidableEq, Repr

inductive Instr where
  | xorEaxEax | testRsiRsi | jzRel8 (disp : UInt8) | addRaxAtRdi
  | advanceRdi8 | decRsi | jnzRel8 (disp : UInt8) | ret

def Instr.encode : Instr → List UInt8
  | .xorEaxEax => [0x31, 0xc0]
  | .testRsiRsi => [0x48, 0x85, 0xf6]
  | .jzRel8 d => [0x74, d]
  | .addRaxAtRdi => [0x48, 0x03, 0x07]
  | .advanceRdi8 => [0x48, 0x83, 0xc7, 0x08]
  | .decRsi => [0x48, 0xff, 0xce]
  | .jnzRel8 d => [0x75, d]
  | .ret => [0xc3]

-- This is target assembly, not the `asm!` portable Form ISA notation.
declare_syntax_cat x86SumOp
syntax "xor" "eax" "," "eax" : x86SumOp
syntax "test" "rsi" "," "rsi" : x86SumOp
syntax "jz8" num : x86SumOp
syntax "add" "rax" "," "[" "rdi" "]" : x86SumOp
syntax "add" "rdi" "," num : x86SumOp
syntax "dec" "rsi" : x86SumOp
syntax "jnz8" num : x86SumOp
syntax "ret" : x86SumOp
syntax "x86SumOp%" x86SumOp : term
syntax "x86sum!" "{" (x86SumOp ";")* "}" : term
macro_rules
  | `(x86SumOp% xor eax, eax) => `(Instr.xorEaxEax)
  | `(x86SumOp% test rsi, rsi) => `(Instr.testRsiRsi)
  | `(x86SumOp% jz8 $d:num) => `(Instr.jzRel8 ((⟨$d, by decide⟩ : Fin 256).val.toUInt8))
  | `(x86SumOp% add rax, [rdi]) => `(Instr.addRaxAtRdi)
  | `(x86SumOp% add rdi, $d:num) => `(by
    have _width : ($d : Nat) = 8 := by decide
    exact Instr.advanceRdi8)
  | `(x86SumOp% dec rsi) => `(Instr.decRsi)
  | `(x86SumOp% jnz8 $d:num) => `(Instr.jnzRel8 ((⟨$d, by decide⟩ : Fin 256).val.toUInt8))
  | `(x86SumOp% ret) => `(Instr.ret)
  | `(x86sum! { $[$ops:x86SumOp;]* }) => `(([$[x86SumOp% $ops],*] : List Instr))

def assembly := x86sum! {
  xor eax, eax; test rsi, rsi; jz8 12;
  add rax, [rdi]; add rdi, 8; dec rsi; jnz8 0xf4; ret;
}

def certifiedBytes : List UInt8 := assembly.flatMap Instr.encode

-- Independent recognition pins the opcodes and both branch targets. An edit
-- to the source block cannot silently inherit the old loop interpretation.
def decode : List UInt8 → Option Kernel
  | [0x31,0xc0, 0x48,0x85,0xf6, 0x74,0x0c, 0x48,0x03,0x07,
     0x48,0x83,0xc7,0x08, 0x48,0xff,0xce, 0x75,0xf4, 0xc3] => some .scalar
  | _ => none

structure St where
  pos : Nat
  rest : List UInt64
  acc : UInt64

-- The back edge is taken iff DEC leaves RSI nonzero. Each nonempty
-- iteration loads the current head, advances one word, and decrements RSI.
def loop (p : Nat) (a : UInt64) : List UInt64 → St × Nat
  | [] => (⟨p, [], a⟩, 0)
  | x :: xs => let (t,n) := loop (p+1) (a+x) xs; (t,n+1)

theorem loop_eq (xs : List UInt64) (p : Nat) (a : UInt64) :
    loop p a xs = (⟨p+xs.length, [], xs.foldl (·+·) a⟩, xs.length) := by
  induction xs generalizing p a with
  | nil => rfl
  | cons x xs ih => simp [loop, ih, Nat.add_assoc, Nat.add_comm 1]

def Kernel.run : Kernel → St → St × Nat
  | .scalar, s => loop s.pos 0 s.rest

/-- Competitors can clear RAX, consume one word, or call the scalar kernel.
    Prog predicates may inspect memory for free but cannot update the cursor.
    Optimality is for the full postcondition including pointer advancement,
    NOT an unrestricted lower bound for returning a sum alone. Cost is u64
    load count only: branches and arithmetic contribute zero to this metric. -/
inductive Op where | clear | one | kernel (k : Kernel)

def step : Op → St → St × Cost Unit
  | .clear, s => ({s with acc := 0}, 0)
  | .one, s => match s.rest with
    | [] => (s, 0)
    | x :: xs => (⟨s.pos+1,xs,s.acc+x⟩, ⟨fun _ => 1⟩)
  | .kernel k, s => ((k.run s).1, ⟨fun _ => (k.run s).2⟩)

def iface : Iface Unit := ⟨Op, St, step⟩

def lower (s : St) : Cost Unit := ⟨fun _ => s.rest.length⟩
def spec (s t : St) : Prop := t = ⟨s.pos+s.rest.length, [], s.rest.foldl (·+·) 0⟩

theorem cursor (o : Op) (s : St) : (step o s).1.pos ≤ s.pos + (step o s).2.get () := by
  cases o with
  | clear => exact Nat.le_refl _
  | one => cases h : s.rest <;> simp [step,h]
  | kernel k => cases k; simp [step, Kernel.run, loop_eq]

def declare (bytes : List UInt8) (ok : (decode bytes).isSome) : FnEvidence iface where
  body := .op (.kernel ((decode bytes).get ok))
  spec := spec
  costFn := lower
  lowerBound := lower
  spec_ok s := by generalize (decode bytes).get ok = k; cases k; simp [spec,post,iface,exec,step,Kernel.run,loop_eq]
  cost_exact s := by generalize (decode bytes).get ok = k; cases k; simp [cost,iface,exec,step,Kernel.run,loop_eq,lower]
  lb_valid Q h s _ := by
    have hp := potential_bound step St.pos () cursor Q s
    change (post iface Q s).pos ≤ s.pos + (cost iface Q s).get () at hp
    rw [show post iface Q s = _ from h s] at hp
    exact Nat.le_of_add_le_add_left hp

def checked : FnEvidence iface := declare certifiedBytes (by decide)

def strict : Fn iface .full where
  toFnEvidence := checked
  certificate := fun _ _ => rfl

theorem optimal : Optimal iface checked.spec checked.body := strict.optimal

end FormLang.X86SliceSumFn
