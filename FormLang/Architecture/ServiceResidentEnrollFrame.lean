import FormLang.Architecture.ServiceResidentEnrollRun
import FormLang.Architecture.ServiceResidentEnrollKeep
import FormLang.Architecture.ServiceResidentPrime

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Materialize the live registers instead of installing the expected bank
or regenerating the call stack. Only ZF of the projected flags is exported. -/
def machine (v : S) : XSt :=
  let reg := fun i => match i with
    | 0 => v.ax | 1 => v.cx | 2 => v.dx | 3 => v.bx | 4 => v.sp | 5 => v.bp
    | 6 => v.si | 7 => v.di | 8 => v.r8 | 9 => v.r9 | 10 => v.r10 | 11 => v.r11
    | 12 => v.r12 | 15 => v.r15 | _ => v.base.r i
  {v.base with m := {v.base.m with reg := reg}, zf := v.zf}

/-- Only aligned bank words, nonce, mask scratch and the RBP save may
change before the last five stores. In particular the return slot is live. -/
def Outside (a : Nat) : Prop := a ≠ 0x11afc8 ∧ a ≠ 0x11aff0 ∧ a ≠ 0x11b408 ∧
  (a < 0x11b800 ∨ 0x11b900 ≤ a ∨ a % 8 ≠ 0)

structure Caller (x : XSt) (c : Core) : Prop where
  rbx : c.bx = x.r 3 % W64
  r12 : c.r12 = x.r 12 % W64
  r13 : c.base.r 13 = x.r 13 % W64
  r14 : c.base.r 14 = x.r 14 % W64
  r15 : c.r15 = x.r 15 % W64

structure Frame (x : XSt) (p : Prime.S) (c : Core) : Prop extends Caller x c where
  sp : c.sp = 0x11af90
  mem : ∀ a, Outside a → c.base.m.mem a = p.mem a
  text : Text c.base.m.mem

structure Active (x : XSt) (p : Prime.S) (c : Core) : Prop extends Frame x p c where
  saved : c.base.m.mem 0x11aff0 = x.r 5 % W64

structure Back (x : XSt) (p : Prime.S) (c : Core) : Prop extends Frame x p c where
  bp : c.bp = x.r 5 % W64

variable {x : XSt} {p : Prime.S} {c : Core}

theorem Active.back (a : Active x p c) {q : Field} (late : q ≠ .mask) : Back x p (q.unwind c) := by
  rw [Field.unwind, ite_eq_right late]
  have eq : (c.sp+0x60)%2^64 = 0x11aff0 := by rw [a.sp]
  refine ⟨⟨⟨a.rbx,a.r12,a.r13,a.r14,a.r15⟩,a.sp,a.mem,a.text⟩,?_⟩
  change c.base.m.mem ((c.sp+0x60)%2^64) % 2^64 = _
  rw [eq, a.saved]
  exact Nat.mod_mod _ _

#print axioms machine
#print axioms Active.back

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
