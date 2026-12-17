import FormLang.Architecture.ServiceResidentBootstrapSession

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}

/-- Count positions even when the same owner submits again. This includes a
last publication whose acknowledgement failed. A selection refused by
the serial guard does not contribute an entry. -/
theorem Run.atIndex (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) {i e}
    (hit : (log rows xs)[i]? = some e) :
    ∃ row, Occurrence ram x h f st d 0 (Sys.KResident.bank h.accounts) (log rows xs) i e row := by
  unfold log at hit
  by_cases lt : i < (rows.map Row.entry).length
  · rw [List.getElem?_append_left lt] at hit
    obtain ⟨row,o⟩ := atBatch r.first (u := Sys.KResident.bank h.accounts) (fun _ _ => rfl) hit
    exact ⟨row,o.left lt (records xs)⟩
  have le := Nat.le_of_not_lt lt
  rw [List.getElem?_append_right le] at hit
  cases r.rest with
  | refused => simp [records] at hit
  | drained debit agree later =>
    obtain ⟨row,o⟩ := atSession later agree hit
    have joined := o.right debit
    rw [Nat.add_sub_of_le le] at joined
    exact ⟨row,joined⟩

/-- Both the selector input and the CPU it hands to the service see the
balances determined by the entire preceding publication history. -/
theorem Occurrence.bank_at {bank es i e row}
    (o : Occurrence ram x h f st d n bank es i e row) :
    ∃ t, History n bank (es.take i) (n+i) t ∧
      ∀ k, k < 16 → Admission.account Admission.bankLayout row.input k = t k ∧
        Admission.account Admission.bankLayout row.sel k = t k := by
  obtain ⟨_,a⟩ := o.attempt
  obtain ⟨t,hist,same⟩ := o.ledger
  obtain ⟨_,_,d⟩ := a.job.settled.projected
  refine ⟨t,hist,fun k hk => ⟨(a.before.live.held k hk).trans (same k hk),?_⟩⟩
  rw [d.before.held k hk, a.source]
  exact same k hk

#print axioms Run.atIndex
#print axioms Occurrence.bank_at

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
