import FormLang.Architecture.ServiceResidentTransmit

/-! Receive prefixes and status counts in the fixed 64-bit resident projection. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem received {st i j ok ops} {xs : List UInt8}
    (p : Traffic.Walk st i (Traffic.receive xs) j ok ops) :
    ops = Traffic.receive (xs.take ops.length) ∧ (ok = true ↔ ops.length = xs.length) ∧
    i+ops.length+(if ok then 0 else 1) ≤ j ∧
    j ≤ i+1000000*(ops.length+(if ok then 0 else 1)) := by
  induction xs generalizing i ops with
  | nil => cases p; simp [Traffic.receive]
  | cons x xs ih =>
    cases p with
    | stop h =>
      refine ⟨rfl, by simp, ?_⟩
      simp only [List.length_nil, Bool.false_eq_true, ↓reduceIte]
      rcases Nonce.failure h with ⟨eq, _⟩ | ⟨n, lt, eq, _⟩ <;> omega
    | move h tail =>
      obtain ⟨prefixEq, full, lo, hi⟩ := ih tail
      obtain ⟨n, lt, eq, _⟩ := Nonce.success h
      simp only [List.length_cons, Nat.succ.injEq]
      exact ⟨congrArg (List.cons (.rx x)) prefixEq, full, by omega, by omega⟩

theorem window_src (d : Status) (r n : Nat) :
    ServiceResident.Raw.Follows d r (Traffic.receive (ServiceResident.Raw.window d r n)) := by
  simp [ServiceResident.Raw.Follows, Traffic.receive_stream, ServiceResident.Raw.window_length]

#print axioms received
#print axioms window_src
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
