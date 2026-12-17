import FormLang.Architecture.ServiceResidentAnswerPublication

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- Publication preserves the sanitation certificate on the actual pre-send CPU. -/
theorem Publication.sanitized {ram fs b e v} (p : Publication b e v)
    (h : Controller.Sanitized ram e fs (Controller.publish b e.frame.owner)) :
    Controller.Sanitized ram e fs v := by
  refine ⟨?_, h.fresh.transport (fun a _ => congrFun p.memory a),
    h.pending.transport (fun a _ _ => congrFun p.memory a), ?_⟩
  · intro a lo hi
    rw [← h.stage a lo hi, byte, byte, p.memory]
  · intro d hd
    rw [← h.slot d hd, byte, byte, p.memory]

theorem Publication.bank {b e v t} (p : Publication b e v)
    (h : Admission.Holds t (Controller.publish b e.frame.owner)) : Admission.Holds t v :=
  h.transport fun a _ _ => congrFun p.memory a

#print axioms Publication.sanitized
#print axioms Publication.bank

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
