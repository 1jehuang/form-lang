import FormLang.Architecture.ServiceResidentRenewLast
import FormLang.Architecture.ServiceResidentRenewFront
import FormLang.Architecture.ServiceResidentRenewAnchor
import FormLang.Architecture.ServiceResidentRenewNonempty

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KResident (play)

private theorem rounds {ram f h origin s x bs rs es z xs ops a k}
    (p : Issue.Trace ram f h origin s x bs rs es z xs ops a k) (ne : bs ≠ []) :
    Ending h.nonce (Traffic.rounds h s bs) es xs := by
  induction p with
  | stop => exact (ne rfl).elim
  | turn t tail ih =>
    simp only [Traffic.rounds, Traffic.turn, List.append_assoc]
    apply Ending.skip
    cases tail with
    | stop =>
      simp only [List.append_nil]
      exact last t.path.steps t.path.live.seq (nonempty t.valid)
    | turn => exact front t.path.steps t.path.live.seq (ih (by simp))

private theorem empty {ram f h origin s x rs es z xs ops a k}
    (p : Issue.Trace ram f h origin s x [] rs es z xs ops a k) : es = [] ∧ xs = [] := by
  cases p
  exact ⟨rfl,rfl⟩

/-- The indexed slots are partitioned only once. In addition to the live
NEXT promises, the final slot has the precise STOP and DONE suffix. -/
theorem timing {ram origin inputs h b bs t u n st j y v z rs xs a k}
    (r : Issue.Result ram origin inputs h b bs t u n st j y v z rs xs a k) :
    ∃ slots, Transmit.Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots ∧
      Notify.Aligned h.nonce st j (Traffic.schedule h (b::bs)) t.entries xs slots ∧
      Ended h.nonce (Traffic.schedule h (b::bs)) t.entries slots := by
  refine Ending.partition ?_ (Transmit.layout r).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,eq,eq',_,_,first,more⟩ := r.path.path
  rw [eq,eq',Traffic.schedule]
  apply Ending.skip
  simp only [Traffic.rounds, Traffic.turn, List.append_assoc]
  apply Ending.skip
  by_cases done : bs = []
  · subst bs
    obtain ⟨none, noCpu⟩ := empty more.steps
    rw [none,noCpu,List.append_nil,List.append_nil,Traffic.rounds]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,head,_⟩ := r.first
    exact last first.steps first.live.seq (by rw [head]; simp)
  · exact front first.steps first.live.seq (rounds more.steps done)

#print axioms timing

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
