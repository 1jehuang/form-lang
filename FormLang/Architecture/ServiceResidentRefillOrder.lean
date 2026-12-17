import FormLang.Architecture.ServiceResidentRefillDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress

theorem order {i m : Nat} (cursor : i < 16) (mask : BatchMask m) :
    ∃ c : Call, ∃ tail : List Nat, maskOrder i m = c.owner :: tail ∧
      Invocation 16 64 (Sys.Kernel.rec i) (maskFlag m) c ∧ c.output.regs 20 = 1 ∧
      1 ≤ c.probes ∧ c.probes ≤ 16 ∧ c.owner = (i+c.probes)%16 := by
  obtain ⟨xs, last, run, _, _⟩ := seed_drain cursor (maskFlag m)
  obtain ⟨ordered, _, nonempty, _⟩ := mask_drain (r := ⟨xs, last⟩) cursor mask run
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons c cs =>
    cases run.1 with
    | step invocation hit _ =>
      obtain ⟨lo, hi, owner⟩ := Advance.scan ⟨i, cursor, rfl⟩ invocation hit
      exact ⟨c, cs.map Call.owner, ordered.symm, invocation, hit, lo, hi, owner i cursor rfl⟩

#print axioms order

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
