import FormLang.Architecture.ServiceResidentRefusalDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem Armed.rx {origin v st d i r out j l pass n t}
    (a : Armed origin v) (h : Echo.Outcome v st d i r out j l pass n t) :
    Armed origin (Echo.machine t) := by
  have frame := h.path.frame
  have keep : ∀ p, ¬ Echo.Scratch p → (Echo.machine t).m.mem p = v.m.mem p := frame.2.2.1
  refine ⟨⟨a.saved.transport ?_, a.text.move ?_, ?_⟩, a.code.keep ?_, h.stack.trans a.sp,
    ServiceResidentWipe.ready_frame a.pages ?_⟩
  · exact fun p lo _ => keep p (by unfold Echo.Scratch; omega)
  · intro p site
    exact keep p (by unfold ServiceResidentWipe.Scrub.Site at site; unfold Echo.Scratch; omega)
  · change t.base.r 14 = 0
    rw [frame.2.1]
    exact a.zero
  · exact fun p lo _ => keep p (by unfold Echo.Scratch; omega)
  · intro p off
    change ServicePlatformInitBytes.byte (Echo.machine t) p = ServicePlatformInitBytes.byte v p
    unfold ServicePlatformInitBytes.byte
    rw [keep _ (by unfold Written Scanned at off; unfold Echo.Scratch; omega)]

#print axioms Armed.rx
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
