import FormLang.Architecture.ServiceResidentAbort
import FormLang.Architecture.ServiceResidentAbortIntake

namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es : List Entry}
  {s : State} {k : Nat} {b : Batch}

/-- Every staged prefix preserves the saved frame and agrees with the prior
state after wiping. This concerns the memory projection, not C execution. -/
theorem received (p : Online ram x f h input output bs rs es s y k)
    (ok : Batch.Valid h s b) (n : Nat) :
    Shutdown x y (staged y b n) ((staged y b n).set 1 (if n < 2 then 0 else seed h.enabled b.mask)) := by
  obtain ⟨regs, mem⟩ := staged_frame ok y n
  have saved := p.close.saved.transport fun a lo hi => mem a (by omega) (by omega) (by omega)
  have live := p.close.run.live
  rw [zero ok, ite_self]
  refine shutdown_of_post saved (Return.failed (by rw [regs]; exact live.sp) saved.ra) ?_ live.terminal.after
  funext a
  rw [ServiceResidentWipe.exact Return.wipeCode, ServiceResidentWipe.exact Return.wipeCode]
  split
  · rfl
  · next h =>
      unfold ServiceResidentWipe.Written ServiceResidentWipe.Scanned at h
      simp only [bytes, Scrub.Low.byte, mem (cell a) (by unfold cell; omega)
        (by unfold cell; omega) (by unfold cell; omega)]

#print axioms received
end FormLang.Architecture.ServiceResident.Abort
