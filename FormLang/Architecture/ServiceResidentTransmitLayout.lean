import FormLang.Architecture.ServiceResidentTransmitTimeline

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open Sys.KResident (Header State Batch play)
private theorem traceEntries {ram f h origin s x bs rs es z xs ops a k}
    (p : Issue.Trace ram f h origin s x bs rs es z xs ops a k) : es = entries s bs := by
  induction p with
  | stop => rfl
  | turn _ _ ih => rw [entries, ih]

private theorem exchangeLayout {nonce ops rest} (es : List Entry) (p : Layout nonce ops rest) :
    Layout nonce (Traffic.exchange nonce es ++ ops) (es ++ rest) := by
  induction es with
  | nil => exact p
  | cons e es ih =>
    simp only [Traffic.exchange, List.flatMap_cons, List.append_assoc, List.cons_append]
    exact .row e ih

private theorem roundsLayout (h : Header) (s : State) (bs : List Batch) :
    Layout h.nonce (Traffic.rounds h s bs) (entries s bs) := by
  induction bs generalizing s with
  | nil => exact .stop _
  | cons b bs ih =>
    simp only [Traffic.rounds, Traffic.turn, List.append_assoc, entries]
    exact .skip _ (exchangeLayout _ (.skip _ (ih _)))

theorem layout {ram origin inputs h b bs t u n st j y v z rs xs a k}
    (r : Issue.Result ram origin inputs h b bs t u n st j y v z rs xs a k) :
    Layout h.nonce (Traffic.schedule h (b::bs)) t.entries ∧
    Traffic.Walk st 0 (Traffic.schedule h (b::bs)) j true (Traffic.schedule h (b::bs)) := by
  constructor
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,eq,_,_,_,_,d⟩ := r.path.path
    rw [eq, traceEntries d.steps]
    exact .skip (Traffic.startup h) (roundsLayout h h.start (b::bs))
  · obtain ⟨_,_,eq,pre,last⟩ := r.done.final
    rw [eq]
    exact pre.append (.move last (.done j))

#print axioms layout

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
