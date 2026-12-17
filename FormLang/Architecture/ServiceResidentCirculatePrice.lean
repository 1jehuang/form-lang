import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateFlight
import FormLang.Architecture.ServiceResidentCirculateSelect

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

theorem Attempt.price (p : Attempt ram origin h f u w n s es row) :
    1527 ≤ row.price ∧ row.price ≤ 416051828 ∧
    (∀ z, row.last = .ack z → row.price ≤ 416031300) := by
  have scan := p.scan.cost
  have work := (charge p.job).2.2
  obtain ⟨lo, hi, ack, _⟩ := p.exchange.bounds
  unfold Row.price
  refine ⟨by omega, by omega, ?_⟩
  intro z hz
  have := ack z hz
  omega

/-- Only an ACK can precede another row, so refusal and terminal selection
share one allowance in the fixed 64-bit resident projection. -/
theorem Chain.price (p : Chain ram origin h f u w n s es first x io rows out) :
    1527 * rows.length + out.extra ≤ invoice rows out ∧
    invoice rows out ≤ 416031300 * rows.length + 20835 := by
  induction p with
  | done => simp [invoice, End.extra]
  | full _ scan _ _ _ =>
    have := scan.cost
    simp [invoice, End.extra] <;> omega
  | refused a _ =>
    have := a.price
    simp only [invoice, End.extra, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil]
    omega
  | more a _ ih =>
    have lo := a.price.1
    have hi := a.price.2.2 _ rfl
    simp only [invoice, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at ih ⊢
    omega

#print axioms Attempt.price
#print axioms Chain.price

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
