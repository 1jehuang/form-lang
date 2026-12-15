import FormLang.Architecture.ServicePilotRetirement
import FormLang.Architecture.ServicePilotTickFailTail

/-! The synchronous mismatch does not return from trace. Check the relocated
CALL, keep its stack write, and evaluate the MOV/CMP/JNE on that callee.
This is an identity-memory projection of trace, not a fetch model or a
claim that all possible faults reach the handler. Scratch flags and the
other handler temporaries are not outputs of this projection. -/
namespace FormLang.Architecture.ServicePilotFaultTrace
open Backend.X64 BootInterrupt
open ServicePilotWitnessElf (pilot pilotView)
open BootSerialAccess (Site caller Push)
open ServicePilotTickFailTail (Failed)
open Sys.KBootPages (le)

def site : Site := ⟨0x1290,0x100506,0x100295⟩

theorem linked : BootSerialAccess.decode 0x1290 0x1290
    (pilot.extract 0x1290 0x1295).data.toList = some site := by
  rw [pilotView.extract]
  decide +kernel

/-- Only the checked MOV absolute, CMP [RSP+disp32] and JNE forward
are interpreted. A matching frame would reach RET, not the error arm. -/
def branch (b : ByteArray) (z : XSt) : Option Nat := do
  let code := b.extract 0x1506 0x151d
  guard (code == ServicePilotHandler.traceBytes)
  let expected := z.m.mem (le code 4 4)
  let vector := z.m.mem (z.r RSP + le code 12 4)
  return if vector = expected then 0x10051c else 0x10051c + le code 18 4

theorem compare (z : XSt) : branch pilot z = some
    (if z.m.mem (z.r RSP + 128) = z.m.mem 0x117000 then 0x10051c else 0x100629) := by
  have bytes := ServicePilotRetirement.pilot_checks.handler
  simp only [ServicePilotHandler.check, Bool.and_eq_true, beq_iff_eq] at bytes
  unfold branch
  rw [bytes.1.2]
  have fixed : le ServicePilotHandler.traceBytes 4 4 = 0x117000 ∧
      le ServicePilotHandler.traceBytes 12 4 = 128 ∧
      0x10051c + le ServicePilotHandler.traceBytes 18 4 = 0x100629 := by decide +kernel
  simp only [fixed.1, fixed.2.1, fixed.2.2]
  rfl

/-- The saved state includes the relocation of the CALL, not the paired
image's trace address. -/
def issue (irq : XSt) : Option (Nat × XSt) := do
  let c ← BootSerialAccess.decode 0x1290 0x1290 (pilot.extract 0x1290 0x1295).data.toList
  return (c.target, BootCallSite.call (caller irq) c.ra)

structure Refused (irq z : XSt) : Prop where
  call : issue irq = some (0x100506,z)
  stack : Push (caller irq) z false 0 site
  vector : z.m.mem (z.r RSP + 128) = irq.m.mem (irq.r RSP)
  expected : z.m.mem 0x117000 = irq.m.mem 0x117000
  branch : ServicePilotFaultTrace.branch pilot z = some 0x100629
  fail : ∀ s j, Failed z s j (ServicePilotTickFailTail.run z s j)

variable {irq z : XSt}

theorem Refused.unchanged (h : Refused irq z) {a : Nat} (ne : a ≠ 0x10cf48) :
    z.m.mem a = (save irq).m.mem a := by
  rw [h.stack.store, X86.upd, show BootSerialAccess.word false 0 = 0x10cf48 by decide, ite_eq_right ne]
  unfold caller
  generalize save irq = y
  rfl

private theorem refused {y : XSt} (inc : Incoming irq false) (h : Saved irq y false)
    (eq : save irq = y) (bad : irq.m.mem (irq.r RSP) ≠ irq.m.mem 0x117000) :
    ∃ z, Refused irq z := by
  let a := y.set 3 (y.m.mem current)
  have caller_eq : caller irq = a := by rw [caller,eq]
  have level : BootSerialAccess.Level a false 0 := ⟨h.sp,h.stackPage⟩
  let z := BootCallSite.call a site.ra
  have p : Push a z false 0 site := BootSerialAccess.push level (by decide) site
  have keep (q : Nat) (ne : q ≠ 0x10cf48) : z.m.mem q = y.m.mem q := by
    rw [p.store, X86.upd, show BootSerialAccess.word false 0 = 0x10cf48 by decide, ite_eq_right ne]; rfl
  have v : z.m.mem (z.r RSP + 128) = irq.m.mem (irq.r RSP) := by
    rw [p.sp, keep _ (by decide)]
    exact h.fields 0
  have e : z.m.mem 0x117000 = irq.m.mem 0x117000 := by
    rw [keep _ (by decide)]
    have f := h.fields (0x117000 - (frame false + 120))
    rw [inc.sp] at f
    exact f
  refine ⟨z, ?_, caller_eq.symm ▸ p, v, e, ?_, ServicePilotTickFailTail.fail _⟩
  · rw [issue, linked, caller_eq]; rfl
  · rw [compare,v,e,ite_eq_right bad]

theorem reject (h : Incoming irq false) (sync : irq.m.mem (irq.r RSP) ≠ 32)
    (bad : irq.m.mem (irq.r RSP) ≠ irq.m.mem 0x117000) :
    ServicePilotHandler.handle pilot irq = some ⟨.failed,false,irq.m.mem (BootPair.token false+40)⟩ ∧
      ∃ z, Refused irq z := by
  obtain ⟨saved,handle⟩ := ServicePilotHandler.incoming ServicePilotRetirement.pilot_checks.handler h
  rw [ServicePilotHandler.mismatch sync bad] at handle
  exact ⟨handle,refused h saved rfl bad⟩

#print axioms linked
#print axioms compare
#print axioms reject
end FormLang.Architecture.ServicePilotFaultTrace
