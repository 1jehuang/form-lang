import FormLang.Architecture.ServiceResidentRefillView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {z : Done.State} {ie : Bool} {irq : Mask.Supply}

/-- Fixed resident projection steps after admission, excluding the idle wait. -/
theorem Outcome.bound (p : Outcome ram origin h i count bank s u w m z) :
    153 ≤ m ∧ m ≤ 34560090532 ∧ (∀ t, z = .active t → m ≤ 34560030455) := by
  cases p with
  | probe loaded =>
    obtain ⟨_, _, lo, hi, _⟩ := loaded.charge
    exact ⟨lo, Nat.le_trans hi (by decide), fun _ _ => hi⟩
  | abort _ bad =>
    have := bad.ticks
    exact ⟨by omega, by omega, fun _ eq => nomatch eq⟩

#print axioms Outcome.bound

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
