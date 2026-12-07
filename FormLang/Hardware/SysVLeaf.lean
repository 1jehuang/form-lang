import Std

/-! Ordinary SysV AMD64 user-mode leaf boundary, base 16-byte stack alignment.
Reference: x86-64 psABI 1.0 §3.2.1–3.2.3. Excludes stack-passed vectors,
varargs, floating-point environment, unwinding, and kernel entry. This is the
integer register/stack/DF projection, not a complete ABI verifier. -/
namespace FormLang.Hardware.SysVLeaf

inductive Gpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

def saved : List Gpr := [.rbx,.rbp,.r12,.r13,.r14,.r15]
def args : List Gpr := [.rdi,.rsi,.rdx,.rcx,.r8,.r9]

structure State where
  reg : Gpr → UInt64
  rip : UInt64
  df : Bool

/-- RSP points at the return address at entry. The caller supplies readable
stack and a valid return target; this predicate does not establish either. -/
def entry (s : State) := (s.reg .rsp).toNat % 16 = 8 ∧ s.df = false

def returned (before after : State) (address : UInt64) : Prop :=
  (∀ r ∈ saved, after.reg r = before.reg r) ∧ after.reg .rsp = before.reg .rsp + 8 ∧
  after.rip = address ∧ after.df = false

/-- Integer return and near RET effects projected onto the exposed state. -/
def finish (s : State) (value address : UInt64) : State :=
  ⟨fun r => if r = .rsp then s.reg .rsp + 8 else if r = .rax then value else s.reg r,
   address, s.df⟩

theorem finish_ok (s : State) (v addr : UInt64) (h : entry s) :
    returned s (finish s v addr) addr ∧ (finish s v addr).reg .rax = v := by
  refine ⟨⟨?_, by simp [finish], rfl, h.2⟩, by simp [finish]⟩
  intro r hr
  cases r <;> simp_all [saved, finish]

end FormLang.Hardware.SysVLeaf
