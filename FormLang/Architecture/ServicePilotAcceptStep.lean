import FormLang.Architecture.ServicePilotTimerDeliver

/-! # Instruction-boundary interrupt acceptance

`ServicePilotTimerDeliver.accept` is a spec premise: the X86 trap model has
no step that takes a pending external interrupt. This file gives a minimal
boundary relation over `Sys.X86Trap.St`, extended only with the two pieces
of CPU state the SDM consults (Intel SDM 325462 Vol. 3A §6.8.1, §6.8.3,
§6.9): the STI/MOV SS interrupt shadow and the vector pending from the PIC.

* `Boundary`, `take`: the vector accepted at a boundary, `none` unless
  IF = 1, no shadow, CPL 3 (the pilot only waits in user mode).
* `step`: `take` followed by `ServicePilotIDT.invoke` with `sw = false`.
* `step_eq_accept`: on a boundary with no shadow whose pending vector is
  the PIC choice `pick 32 0xfe irr`, `step` is exactly `accept`.
* `masked_none`, `shadow_none`: IF = 0 or an active shadow delivers nothing.
* `Op`, `exec`: guest IF semantics of STI, CLI, POPF (Vol. 2B, STI/CLI/POPF
  operation tables) at CPL 3: STI/CLI fault (#GP, here `none`, a kernel
  entry) when CPL > IOPL, POPF leaves IF and IOPL unchanged when
  CPL > IOPL. `other` stands for every remaining user instruction, which
  does not write RFLAGS.IF/IOPL (modelled as identity on flags).
* `guest_if_stable`: from user RFLAGS 0x202 (IF = 1, IOPL = 0), any guest
  run that does not enter the kernel keeps IF = 1 and IOPL = 0.

Gaps: `Op` is an abstraction of the guest ISA, not decoded bytes; the
pending vector is a premise of the boundary state (PIC timing stays open);
NMI/SMI/exception priority over INTR is not modelled. -/
namespace FormLang.Architecture.ServicePilotAcceptStep
open Backend.X64 ServicePilotTimerDeliver
open Sys.X86Trap (St cpl)

structure Boundary where
  u : St
  shadow : Bool
  pending : Option Nat

def take (s : Boundary) : Option Nat :=
  if cpl s.u = 3 ∧ ifSet s.u = true ∧ s.shadow = false then s.pending else none

def step (b : ByteArray) (x : XSt) (gf : Nat → Nat) (s : Boundary) : Option XSt :=
  (take s).bind fun v => ServicePilotIDT.invoke b v false x s.u gf

/-- The boundary seen by `accept`: no shadow, PIC vector pending. -/
def ofPic (irr : Nat → Bool) (u : St) : Boundary := ⟨u, false, pick 32 0xfe irr⟩

theorem take_eq_ack (irr : Nat → Bool) (u : St) : take (ofPic irr u) = acknowledged irr u := by
  unfold take ofPic acknowledged
  rw [pic_base, pic_mask]
  by_cases h : cpl u = 3 <;> by_cases i : ifSet u = true <;> simp [h, i, guard, failure]

theorem step_eq_accept (b : ByteArray) (irr : Nat → Bool) (x : XSt) (u : St) (gf : Nat → Nat) :
    step b x gf (ofPic irr u) = accept b irr x u gf := by
  simp only [step, accept, take_eq_ack]; rfl

theorem masked_none (s : Boundary) (h : ifSet s.u = false) : take s = none := by
  simp [take, h]

theorem shadow_none (s : Boundary) (h : s.shadow = true) : take s = none := by
  simp [take, h]

theorem step_masked (b : ByteArray) (x : XSt) (gf : Nat → Nat) (s : Boundary)
    (h : ifSet s.u = false ∨ s.shadow = true) : step b x gf s = none := by
  rcases h with h | h <;> simp [step, masked_none, shadow_none, h]

/-! ## Guest cannot change IF -/

def iopl (r : Nat) : Nat := r / 4096 % 4

/-- POPF at CPL > IOPL: IF (bit 9) and IOPL (bits 12,13) kept from `old`,
every other bit taken from the popped value `v`. -/
def popfFlags (old v : Nat) : Nat :=
  v % 512 + 512 * (old / 512 % 2) + 1024 * (v / 1024 % 4) + 4096 * (old / 4096 % 4)
    + 16384 * (v / 16384)

theorem popf_if (old v : Nat) : popfFlags old v / 512 % 2 = old / 512 % 2 := by
  unfold popfFlags; omega

theorem popf_iopl (old v : Nat) : iopl (popfFlags old v) = iopl old := by
  unfold popfFlags iopl; omega

inductive Op | sti | cli | popf (v : Nat) | other

/-- `none` is the #GP kernel entry. Only the CPL > IOPL rows matter here;
at CPL ≤ IOPL the instruction is outside this model (also `none`). -/
def exec (o : Op) (u : St) : Option St :=
  match o with
  | .sti | .cli => none
  | .popf v => if cpl u ≤ iopl u.rflags then none
               else some { u with rflags := popfFlags u.rflags v }
  | .other => some u

def execAll : List Op → St → Option St
  | [], u => some u
  | o :: os, u => (exec o u).bind (execAll os)

def Inv (u : St) : Prop := cpl u = 3 ∧ ifSet u = true ∧ iopl u.rflags = 0

theorem exec_inv (o : Op) (u u' : St) (h : Inv u) (e : exec o u = some u') : Inv u' := by
  obtain ⟨c, i, p⟩ := h
  cases o with
  | sti => simp [exec] at e
  | cli => simp [exec] at e
  | other => simp [exec] at e; subst e; exact ⟨c, i, p⟩
  | popf v =>
    simp only [exec, c, p, show ¬ (3 ≤ 0) by omega, ite_false, Option.some.injEq] at e
    subst e
    refine ⟨c, ?_, by simp [popf_iopl, p]⟩
    simp only [ifSet, beq_iff_eq] at i ⊢; rw [popf_if]; exact i

/-- Main result: guest code between kernel entries keeps IF = 1, IOPL = 0. -/
theorem guest_if_stable (os : List Op) (u u' : St) (h : Inv u) (e : execAll os u = some u') :
    Inv u' := by
  induction os generalizing u with
  | nil => simp [execAll] at e; subst e; exact h
  | cons o os ih =>
    simp only [execAll] at e
    cases hx : exec o u with
    | none => rw [hx] at e; simp at e
    | some w => rw [hx, Option.bind_some] at e; exact ih w (exec_inv o u w h hx) e

/-- STI and CLI at CPL 3 never complete in user mode. -/
theorem sti_cli_fault (u : St) : exec .sti u = none ∧ exec .cli u = none := ⟨rfl, rfl⟩

/-- The pilot user RFLAGS 0x202 with CS 0x23 satisfies the invariant. -/
theorem inv_0x202 (u : St) (cs : u.cs = 0x23) (f : u.rflags = 0x202) : Inv u := by
  refine ⟨by simp [cpl, cs], ?_, by simp [iopl, f]⟩
  simp [ifSet, f]

/-- Combined: after any guest run from the pilot entry state, the next
boundary without shadow takes the PIC vector, and IRQ0 gives the timer. -/
theorem guest_then_accept (os : List Op) (u u' : St) (cs : u.cs = 0x23) (f : u.rflags = 0x202)
    (e : execAll os u = some u') (irr : Nat → Bool) (raised : irr 0 = true) :
    take (ofPic irr u') = some 32 := by
  obtain ⟨c, i, _⟩ := guest_if_stable os u u' (inv_0x202 u cs f) e
  rw [take_eq_ack]; exact ack_irq0 irr raised u' c i

#print axioms step_eq_accept
#print axioms step_masked
#print axioms guest_if_stable
#print axioms guest_then_accept

end FormLang.Architecture.ServicePilotAcceptStep
