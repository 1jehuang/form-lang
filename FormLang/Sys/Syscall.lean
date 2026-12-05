import FormLang.Sys.Kernel
import FormLang.TenancySpec

/-!
# A syscall dispatcher in `Sys` that refines `Tenancy.Spec` (fenced)

The abstract model `Tenancy.Spec.step own P true u` has three operations: owned
load, owned store, and the bounds-checked side door `call i` behind a speculation
barrier. `dispatch` implements all three as one `Sys` program.

Calling convention:

| reg | meaning                                    |
|-----|--------------------------------------------|
| r0  | opcode: `0` = ld, `1` = st, otherwise call |
| r1  | address / index                            |
| r2  | value (for st)                             |
| r3  | caller's region base                       |
| r4  | caller's region limit                      |

The result is returned in `r16`. Ownership is checked in the code with
truncating subtraction: `(base - a) + (a + 1 - limit) = 0 ↔ base ≤ a < limit`.

* `dispatch_refines`: for every op and every machine state matching the abstract
  memory, the dispatcher terminates, its memory is the spec's next memory and its
  result register is the spec's result. Only the cache component (not modelled by
  the ISA) is abstracted away. The same theorem pins the flush count: exactly one
  on a call and none on ld/st, so the barrier `fence_ni` relies on is really there.
* `dispatch_isa`: the same, as an ISA run of the compiled image with the same cost.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace FormLang.Sys.Syscall
open Isa Sys
open FormLang.Tenancy.Spec (Op S step)

/-- `0` iff `base ≤ a < limit` (base in `r3`, limit in `r4`). -/
def chk (a : Exp) : Sys Exp := do
  let lo ← sub (arg 3) a
  let one ← imm 1
  let a1 ← add a one
  let hi ← sub a1 (arg 4)
  add lo hi

/-- Checked load into `res`. -/
def ldChk (res z : Exp) : Sys Unit := do
  let ok ← chk (arg 1)
  ifZero ok (do let v ← load (arg 1); setAdd res v z) (pure ())

def dispatch : Sys Exp := do
  let res ← imm 0
  let z ← imm 0
  ifZero (arg 0) (ldChk res z) (do
    let one ← imm 1
    let c ← sub (arg 0) one
    ifZero c
      (do let ok ← chk (arg 1); ifZero ok (store (arg 1) (arg 2)) (pure ()))
      (do fence; ldChk res z))
  return res

def RES : Nat := 16

def chkCode (d0 d1 d2 d3 d4 : Nat) (h : Stmt := .basic (.sub d0 3 1)) : Stmt :=
  ((((h.seq (.basic (.li d1 1))).seq (.basic (.add d2 1 d1))).seq
    (.basic (.sub d3 d2 4))).seq (.basic (.add d4 d0 d3)))

def dispatchCode : Stmt :=
  ((Stmt.basic (.li 16 0)).seq (.basic (.li 17 0))).seq
  (.ifz 0
    ((chkCode 18 19 20 21 22).seq
      (.ifz 22 ((Stmt.basic (.ld 23 1)).seq (.basic (.add 16 23 17))) (.asm [])))
    (((Stmt.basic (.li 24 1)).seq (.basic (.sub 25 0 24))).seq
      (.ifz 25
        ((chkCode 26 27 28 29 30).seq (.ifz 30 (.basic (.st 1 2)) (.asm [])))
        ((chkCode 31 32 33 34 35 ((Stmt.basic .fence).seq (.basic (.sub 31 3 1)))).seq
          (.ifz 35 ((Stmt.basic (.ld 36 1)).seq (.basic (.add 16 36 17))) (.asm []))))))

theorem dispatch_code : gen dispatch = dispatchCode := rfl

/-- Opcode encoding. -/
def opCode : Op → Nat | .ld _ => 0 | .st _ _ => 1 | .call _ => 2
def opAddr : Op → Nat | .ld a => a | .st a _ => a | .call i => i
def opVal : Op → Nat | .st _ v => v | _ => 0

theorem chk_iff (a b l : Nat) : b - a + (a + 1 - l) = 0 ↔ b ≤ a ∧ a < l := by omega

/-- **Refinement.** -/
theorem dispatch_refines {Tn : Type} [DecidableEq Tn] (own : Nat → Tn) (P : Nat) (u : Tn)
    (o : Op) (s : S Tn) (st : MSt)
    (hown : ∀ a, own a = u ↔ st.regs 3 ≤ a ∧ a < st.regs 4)
    (h0 : st.regs 0 = opCode o) (h1 : st.regs 1 = opAddr o) (h2 : st.regs 2 = opVal o)
    (hm : st.mem = s.mem) :
    ∃ st' c, Eval (gen dispatch) st st' c ∧
      st'.mem = (step own P true u o s).1.mem ∧ st'.regs RES = (step own P true u o s).2.1 ∧
      c.get .flush = (match o with | .call _ => 1 | _ => 0) := by
  suffices h : ∃ p, exec 20 dispatchCode st = some p ∧ p.1.mem = (step own P true u o s).1.mem ∧
      p.1.regs RES = (step own P true u o s).2.1 ∧
      p.2.get .flush = (match o with | .call _ => 1 | _ => 0) by
    obtain ⟨⟨st', c⟩, he, h⟩ := h
    exact ⟨st', c, dispatch_code ▸ exec_sound _ _ _ _ _ he, h⟩
  have hk := hown (opAddr o)
  by_cases hc : st.regs 3 ≤ opAddr o ∧ opAddr o < st.regs 4
  · have e1 : st.regs 3 - opAddr o = 0 := by omega
    have e2 : opAddr o + 1 - st.regs 4 = 0 := by omega
    have ho := hk.2 hc
    cases o <;> simp only [opCode, opAddr, opVal] at h0 h1 h2 e1 e2 ho <;>
      simp [dispatchCode, chkCode, exec, execB, upd, step, Tenancy.Spec.touch, RES, bcost, brC, mk,
        h0, h1, h2, e1, e2, ho, hm] <;> (try (funext x; simp [upd]))
  · have e : ¬ (st.regs 3 - opAddr o = 0 ∧ opAddr o + 1 - st.regs 4 = 0) := by omega
    have ho : ¬ own (opAddr o) = u := fun h => hc (hk.1 h)
    cases o <;> simp only [opCode, opAddr, opVal] at h0 h1 h2 e ho <;>
      simp [dispatchCode, chkCode, exec, execB, upd, step, Tenancy.Spec.touch, RES, bcost, brC, mk,
        h0, h1, h2, e, ho, hm]

/-- **Refinement on the ISA.** -/
theorem dispatch_isa {Tn : Type} [DecidableEq Tn] (own : Nat → Tn) (P : Nat) (u : Tn)
    (o : Op) (s : S Tn) (st : MSt)
    (hown : ∀ a, own a = u ↔ st.regs 3 ≤ a ∧ a < st.regs 4)
    (h0 : st.regs 0 = opCode o) (h1 : st.regs 1 = opAddr o) (h2 : st.regs 2 = opVal o)
    (hm : st.mem = s.mem) :
    ∃ st' c, Steps (compile (gen dispatch)) 0 st (compile (gen dispatch)).length st' c ∧
      st'.mem = (step own P true u o s).1.mem ∧ st'.regs RES = (step own P true u o s).2.1 ∧
      c.get .flush = (match o with | .call _ => 1 | _ => 0) := by
  obtain ⟨st', c, he, h⟩ := dispatch_refines own P u o s st hown h0 h1 h2 hm
  exact ⟨st', c, sys_correct _ he, h⟩

end FormLang.Sys.Syscall
