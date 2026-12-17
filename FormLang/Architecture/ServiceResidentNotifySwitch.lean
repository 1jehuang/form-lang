import FormLang.Architecture.ServiceResidentNotifyOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open ServicePilotSerial (transfer)

private theorem txSame {st alt : Status} {i j b ok}
    (p : Traffic.Poll st i (.tx b) j ok) (same : ∀ q ≥ i, alt q = st q) :
    Traffic.Poll alt i (.tx b) j ok := by
  have eq (k fuel : Nat) (h : i ≤ k) : transfer alt true k fuel = transfer st true k fuel := by
    induction fuel generalizing k with
    | zero => rfl
    | succ n ih => rw [transfer, transfer, same k h, ih (k+1) (by omega)]
  change transfer alt true i (Traffic.uart true).limit = (j,ok)
  rw [eq i _ (Nat.le_refl i)]
  exact p

private theorem sendSame {st alt : Status} {i j ok ops a}
    (p : Traffic.Walk st i (Traffic.send a) j ok ops) (same : ∀ q ≥ i, alt q = st q) :
    Traffic.Walk alt i (Traffic.send a) j ok ops := by
  induction a generalizing i ops with
  | nil => cases p; exact .done _
  | cons x xs ih =>
    cases p with
    | stop h => exact .stop (txSame h same)
    | move h tail =>
      obtain ⟨n, _, eq, _⟩ := Hello.success h
      exact .move (txSame h same) (ih tail fun q hq => same q (by omega))

theorem switch (u : Status) {st : Status} {i count j ok ops}
    (p : Traffic.Walk st i (Traffic.send (payload count)) j ok ops) :
    ∃ alt, (∀ q, q < i → alt q = u q) ∧
      Traffic.Walk alt i (Traffic.send (payload count)) j ok ops ∧
      bill alt i j ok ops.length = bill st i j ok ops.length := by
  let alt : Status := fun q => if q < i then u q else st q
  have same : ∀ q ≥ i, alt q = st q := fun _ h => ite_eq_right (Nat.not_lt.mpr h)
  refine ⟨alt, fun _ h => ite_eq_left h, sendSame p same, ?_⟩
  cases ok with
  | true => simp [bill]
  | false =>
    have lo := (Transmit.sent p).2.2.1
    simp only [Bool.false_eq_true, ↓reduceIte] at lo
    rw [bill, bill, same (j-1) (by omega)]

#print axioms switch
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
