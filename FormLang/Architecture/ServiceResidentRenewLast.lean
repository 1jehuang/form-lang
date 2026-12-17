import FormLang.Architecture.ServiceResidentRenewEnding

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem last {ram f nonce last x cs es z xs ops a k endN}
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k)
    (count : z.m.mem 0x11b400 = endN) (ne : es ≠ []) :
    Ending nonce (Traffic.exchange nonce es ++ (Traffic.advance endN ++ farewell endN)) es xs := by
  induction s with
  | idle => exact (ne rfl).elim
  | @hit x u v w b z m c cs e es n s t xs ops a j k _ _ _ _ _ paid tail ih =>
    simp only [Traffic.exchange, List.flatMap_cons, List.append_assoc]
    cases tail with
    | idle _ miss =>
      have kept := miss.call.frame.keep 0x11b400 (by unfold Scheduler.GP; decide)
        (by unfold Scheduler.Private; decide)
      have eq : endN = e.number := count.symm.trans (kept.trans paid.output.number)
      rw [eq]
      exact .last _ e
    | hit _ pick _ _ _ _ _ =>
      refine .row ?_ (ih count (by simp))
      intro drained
      have zero : (Controller.complete b e.frame.owner).r 13 = 0 :=
        (Echo.completed paid).trans drained
      obtain ⟨mask, bit⟩ := Echo.picked pick
      simp [mask, zero] at bit

#print axioms last

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
