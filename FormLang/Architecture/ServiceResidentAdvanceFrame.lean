import FormLang.Architecture.ServiceResidentRefusal

/-! Return context in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

variable {ram f nonce st d j ops x e a v bank fs t n z}

theorem armed (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    {origin} (h : Refusal.Anchor origin x) : Refusal.Armed origin (Echo.machine z) :=
  ((Refusal.publication h p.sent.origin).tx p.sent.path).rx p.ack

theorem moved {origin x y : XSt} (h : Refusal.Armed origin x) (f : Scheduler.Frame x y)
    (zero : y.r 14 = 0) : Refusal.Armed origin y := by
  refine ⟨⟨ServiceResident.Abort.moved f h.saved,
    h.text.move (ServiceResidentWipe.Scrub.scheduled f), zero⟩,
    h.code.keep ?_, f.sp.trans h.sp, ready_frame h.pages ?_⟩
  · intro p lo hi
    exact f.keep p (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)
  · intro p off
    unfold Written Scanned at off
    change ServicePlatformInitBytes.byte y p = ServicePlatformInitBytes.byte x p
    unfold ServicePlatformInitBytes.byte
    rw [f.keep (p - p % 8) (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)]

#print axioms armed
#print axioms moved
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
