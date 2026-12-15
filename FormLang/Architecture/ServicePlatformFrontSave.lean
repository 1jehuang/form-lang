import FormLang.Architecture.ServicePlatformExitSample

namespace FormLang.Architecture.ServicePlatformFrontSave
open Backend.X64 BootInterrupt

def flags (x : XSt) (cf zf : Bool) := {x with cf, zf}

private theorem pushes (rs : List Nat) (x : XSt) (cf zf : Bool) :
    execL (rs.map .push) (flags x cf zf) = flags (execL (rs.map .push) x) cf zf := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih => exact ih (exec1 (.push r) x)

theorem saved (x : XSt) (cf zf : Bool) :
    execL (BootInterrupt.regs.map .push) (flags (BootInterrupt.cld x) cf zf) =
      flags (BootInterrupt.save x) cf zf :=
  pushes regs (cld x) cf zf

theorem root {x i} (inc : BootInterrupt.Incoming x i) :
    (BootInterrupt.save x).m.cr3 = x.m.cr3 := by
  have sp : (cld x).r RSP = frame i + 120 := inc.sp
  have len : regs.length = 15 := rfl
  have hits (k) (hk : k < regs.length) :
      Dispatch.Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp, show frame i + 120 - 8*(k+1) = frame i + (120 - 8*(k+1)) by omega]
    exact (operand_hits inc).2.2 true _ (by omega)
  exact (Dispatch.Low.pushes regs (cld x) (by decide) (by omega) hits).2.2.2.cr3

end FormLang.Architecture.ServicePlatformFrontSave
