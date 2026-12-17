import FormLang.Architecture.ServiceResidentRefusalDefs
import FormLang.Architecture.ServiceResidentRefusalFlag

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem sweep {ram f nonce last x cs es z xs ops a k origin}
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) (h : Anchor origin x) :
    Packet.Each (fun u _ => Anchor origin u) es xs := by
  induction s with
  | idle => exact .nil
  | hit _ pick _ _ _ d _ ih =>
    obtain ⟨_, _, delivery⟩ := d.projected
    have live : Anchor origin _ :=
      ⟨ServiceResident.Abort.picked pick h.saved,
       h.text.move (ServiceResidentWipe.Scrub.scheduled pick.frame),
       (Refusal.picked pick delivery.before.sp).trans h.zero⟩
    exact .cons live (ih ⟨d.saved live.saved, d.text live.text,
      (Refusal.advanced d).trans live.zero⟩)

#print axioms sweep
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
