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

def decode : List UInt8 → Option Kernel
  | [0x31,0xc0, 0x48,0x85,0xf6, 0x74,0x0c, 0x48,0x03,0x07,
     0x48,0x83,0xc7,0x08, 0x48,0xff,0xce, 0x75,0xf4, 0xc3] => some .scalar
  | _ => none

-- Extracted from objdump -d --disassemble=form_sum of the linked pilot.
def certifiedBytes : List UInt8 := [0x31,0xc0,0x48,0x85,0xf6,0x74,0x0c,0x48,0x03,0x07,0x48,0x83,0xc7,0x08,0x48,0xff,0xce,0x75,0xf4,0xc3]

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

def declare (bytes : List UInt8) (ok : (decode bytes).isSome) : Fn iface where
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

def checked : Fn iface := declare certifiedBytes (by decide)

theorem optimal : Optimal iface checked.spec checked.body := checked.optimal_of_all (fun _ _ => rfl)

end FormLang.X86SliceSumFn
