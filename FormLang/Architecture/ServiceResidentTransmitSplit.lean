import FormLang.Architecture.ServiceResidentTransmitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem split {st i j ok ops} {a b : List UInt8}
    (p : Traffic.Walk st i (Traffic.send (a ++ b)) j ok ops) :
    (Traffic.Walk st i (Traffic.send a) j false ops ∧ ok = false ∧ ops.length < a.length) ∨
    ∃ k ys, Traffic.Walk st i (Traffic.send a) k true (Traffic.send a) ∧
      Traffic.Walk st k (Traffic.send b) j ok ys ∧ ops = Traffic.send a ++ ys := by
  induction a generalizing i ops with
  | nil => exact .inr ⟨i, ops, .done _, p, rfl⟩
  | cons x a ih =>
    cases p with
    | stop h => exact .inl ⟨.stop h, rfl, Nat.zero_lt_succ _⟩
    | move h tail =>
      rcases ih tail with ⟨bad, eq, lt⟩ | ⟨k, ys, front, rest, rfl⟩
      · exact .inl ⟨.move h bad, eq, Nat.succ_lt_succ lt⟩
      · exact .inr ⟨k, ys, .move h front, rest, rfl⟩

theorem sent {st i j ok ops} {a : List UInt8}
    (p : Traffic.Walk st i (Traffic.send a) j ok ops) :
    ops = Traffic.send (a.take ops.length) ∧ (ok = true ↔ ops.length = a.length) ∧
    i+ops.length+(if ok then 0 else 1) ≤ j ∧
    j ≤ i+1000000*(ops.length+(if ok then 0 else 1)) := by
  induction a generalizing i ops with
  | nil => cases p; simp [Traffic.send]
  | cons x a ih =>
    cases p with
    | stop h =>
      refine ⟨rfl, by simp, ?_⟩
      simp only [List.length_nil, Bool.false_eq_true, ↓reduceIte]
      rcases Hello.failure h with ⟨eq, _⟩ | ⟨n, lt, eq, _⟩ <;> omega
    | move h tail =>
      obtain ⟨prefixEq, full, lo, hi⟩ := ih tail
      obtain ⟨n, lt, eq, _⟩ := Hello.success h
      simp only [List.length_cons, Nat.succ.injEq]
      exact ⟨congrArg (List.cons (.tx x)) prefixEq, full, by omega, by omega⟩

#print axioms split
#print axioms sent
end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
