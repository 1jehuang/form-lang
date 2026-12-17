import FormLang.Architecture.ServiceResidentAdvanceRoute

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
open Scrub.Low (byte)

/-- Word-memory preservation through the final scheduler update. -/
theorem preserved {ram e fs bank} {x y : XSt} (s : Controller.Sanitized ram e fs x)
    (h : Admission.Holds bank x) (c : Code x.m.mem)
    (owner : e.frame.owner < 16)
    (mem : ∀ p, ¬Scheduler.Private p → ¬Scheduler.GP p → y.m.mem p = x.m.mem p) :
    Controller.Sanitized ram e fs y ∧ Admission.Holds bank y ∧ Code y.m.mem ∧
    y.m.mem 0x11b400 = x.m.mem 0x11b400 ∧ y.m.mem 0x11b408 = x.m.mem 0x11b408 := by
  have keep (b : Nat) (hb : b ≤ 0x113000 ∨ 0x11b400 ≤ b ∧ b < 0x600000) :
      y.m.mem b = x.m.mem b := mem b (by unfold Scheduler.Private; omega) (by unfold Scheduler.GP; omega)
  refine ⟨⟨?_, s.fresh.transport (fun b hb => keep b (by omega)),
    s.pending.transport (fun b lo hi => keep b (by omega)), ?_⟩,
    h.transport (fun b lo hi => keep b (by omega)), c.keep (fun b lo hi => keep b (by omega)),
    keep _ (by omega), keep _ (by omega)⟩
  · intro b lo hi
    rw [← s.stage b lo hi, byte, byte, keep _ (by unfold cell; omega)]
  · intro j hj
    rw [← s.slot j hj, byte, byte, keep _ (by unfold cell Admission.start; omega)]

#print axioms preserved

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
