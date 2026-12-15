import FormLang.Architecture.ServiceResidentAbortWire

/-! Projected echo reads stop at the first unequal complete field. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem replay {n : Nat} {e : Entry} {bad : Bytes} (len : 17 ≤ bad.length)
    (tail : Bytes) : Traffic.attempted n e (Traffic.attempted n e bad ++ tail) =
      Traffic.attempted n e bad := by
  have cut (i k : Nat) (ik : i ≤ k) (kl : k ≤ 17) :
      (bad.take k ++ tail).take i = bad.take i := by
    rw [List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take, Nat.min_eq_left ik]
  simp only [Traffic.attempted, List.take_drop, show 8 + 8 = 16 by rfl]
  by_cases first : bad.take 8 != putLE 8 n
  · simp only [first, ↓reduceIte, cut 8 8 (by decide) (by decide)]
  by_cases second : (bad.take 16).drop 8 != putLE 8 e.number
  · simp only [first, second, Bool.false_eq_true, ↓reduceIte, cut 8 16 (by decide) (by decide),
      cut 16 16 (by decide) (by decide)]
  · simp only [first, second, Bool.false_eq_true, ↓reduceIte, cut 8 17 (by decide) (by decide),
      cut 16 17 (by decide) (by decide), cut 17 17 (by decide) (by decide)]

theorem attempted {n : Nat} {e : Entry} {bad : Bytes}
    (miss : ∀ rest, bad ≠ e.ack n ++ rest) (len : 17 ≤ bad.length) :
    let a := Traffic.attempted n e bad
    (a.length = 8 ∨ a.length = 16 ∨ a.length = 17) ∧ a = bad.take a.length ∧
    (∀ tail rest, a ++ tail ≠ e.ack n ++ rest) ∧
    (∀ tail, Traffic.attempted n e (a ++ tail) = a) := by
  intro a
  have shape : (a.length = 8 ∨ a.length = 16 ∨ a.length = 17) ∧ a = bad.take a.length := by
    unfold a Traffic.attempted
    (split <;> try split) <;> rw [List.length_take, Nat.min_eq_left (by omega)] <;> simp
  refine ⟨shape.1, shape.2, ?_, replay len⟩
  intro tail rest eq
  have same : Traffic.attempted n e (a ++ tail) = a := replay len tail
  rw [eq] at same
  have full : Traffic.attempted n e (e.ack n ++ rest) = e.ack n := by
    rw [Traffic.attempted, List.take_left' (e.length n).1]
    simp only [Entry.ack, ticket, List.append_assoc, List.take_left' (putLE_length ..),
      List.drop_left' (putLE_length ..)]
    simp
  have good := full.symm.trans same
  apply miss (bad.drop a.length)
  rw [good]
  exact (List.take_append_drop a.length bad).symm.trans (congrArg (· ++ bad.drop a.length) shape.2.symm)

theorem enough {h s b wire pre e post bad} (w : Abort.Wire h s b wire pre e post bad)
    (bound : 17*(play s b).entries.length ≤ wire.length) : 17 ≤ bad.length := by
  rw [w.entries, List.length_append, List.length_cons, w.echo, List.length_append,
    (Traffic.entries_length pre h.nonce).1] at bound
  omega

-- Extending a short capture changes the attempted prefix until the nonce is complete.
example (e : Entry) : Traffic.attempted 0 e [1] = [1] := by rfl
example (e : Entry) (tail : Bytes) :
    Traffic.attempted 0 e ([1,0,0,0,0,0,0,0] ++ tail) = [1,0,0,0,0,0,0,0] := by rfl

#print axioms attempted
#print axioms enough
end FormLang.Architecture.ServiceResident.Raw
