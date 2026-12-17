import FormLang.Architecture.ServiceResidentNotifyTimeline

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

theorem sweep {ram f nonce last x cs es z xs ops a k endN rest gs ys}
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k)
    (count : z.m.mem 0x11b400 = endN) (later : Layout nonce rest gs ys) :
    Layout nonce (Traffic.exchange nonce es ++ (Traffic.advance endN ++ rest))
      (es ++ gs) (xs ++ ys) := by
  induction s with
  | idle => exact .skip (Traffic.advance endN) later
  | @hit x u v w b z m c cs e es n s t xs ops a j k _ _ _ _ _ paid tail ih =>
    simp only [Traffic.exchange, List.flatMap_cons, List.append_assoc, List.cons_append]
    refine .row ?_ (ih count)
    intro drained
    have zero : (Controller.complete b e.frame.owner).r 13 = 0 :=
      (Echo.completed paid).trans drained
    cases tail with
    | idle _ miss =>
      have kept := miss.call.frame.keep 0x11b400 (by unfold Scheduler.GP; decide)
        (by unfold Scheduler.Private; decide)
      have eq : endN = e.number := count.symm.trans (kept.trans paid.output.number)
      exact ⟨rest, by rw [eq]; rfl⟩
    | hit _ pick _ _ _ _ _ =>
      obtain ⟨mask, bit⟩ := Echo.picked pick
      simp [mask, zero] at bit

#print axioms sweep

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
