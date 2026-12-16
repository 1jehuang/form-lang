import FormLang.Architecture.ServiceResidentHelloBill
import FormLang.Architecture.ServiceResidentHelloByte
import FormLang.Architecture.ServiceResidentHelloPoll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

open Traffic

private theorem tight {st : ServicePilotWirePoll.Status} (bs : List UInt8) {i j : Nat}
    (w : Walk st i (send bs) j true (send bs)) (limit : j ≤ i + bs.length) :
    j = i + bs.length ∧ ∀ k, i ≤ k → k < j → Ready st true k := by
  induction bs generalizing i with
  | nil => cases w; exact ⟨rfl, fun _ lo hi => False.elim (by omega)⟩
  | cons b bs ih =>
    cases w with
    | move p tail =>
      obtain ⟨n, _, eq, _, hit⟩ := success p
      rw [List.length_cons] at limit ⊢
      obtain ⟨endEq, rest⟩ := ih tail (by omega)
      refine ⟨by omega, fun k lo hi => ?_⟩
      by_cases first : k = i+n
      · rw [first]; exact hit
      · exact rest k (by omega) hi

private theorem immediate {st : ServicePilotWirePoll.Status} (bs : List UInt8) (i : Nat)
    (hits : ∀ k, i ≤ k → k < i + bs.length → Ready st true k) :
    Walk st i (send bs) (i + bs.length) true (send bs) := by
  induction bs generalizing i with
  | nil => exact .done i
  | cons b bs ih =>
    rw [List.length_cons] at hits ⊢
    rw [show i + (bs.length + 1) = i + 1 + bs.length by omega]
    exact .move (ready (n := 0) (fun _ h => absurd h (Nat.not_lt_zero _))
      (hits i (by omega) (by omega)) (by omega))
      (ih (i+1) fun k lo hi => hits k (by omega) (by omega))

theorem fastest (st : ServicePilotWirePoll.Status) :
    (∃ j, Walk st 0 (send bytes) j true (send bytes) ∧ bill st j true (send bytes).length = 98) ↔
      ∀ i, i < 7 → Ready st true i := by
  simp only [bill, ↓reduceIte, show (send bytes).length = 7 by simp [send, Hello.length]]
  have len := Hello.length
  constructor
  · rintro ⟨j, w, cost⟩ i hi
    exact (tight bytes w (by omega)).2 i (Nat.zero_le _) (by omega)
  · intro hits
    exact ⟨0 + bytes.length, immediate bytes 0 (fun k _ hi => hits k (by omega)), by omega⟩

theorem earliest (st : ServicePilotWirePoll.Status) :
    (∃ j xs, Walk st 0 (send bytes) j false xs ∧ bill st j false xs.length = 8) ↔
      st 0 &&& 0x1e ≠ 0 := by
  constructor
  · rintro ⟨j, xs, _, cost⟩
    simp only [bill, Bool.false_eq_true, ↓reduceIte] at cost
    split at cost
    · omega
    · rename_i bad
      rwa [show j-1 = 0 by omega] at bad
  · intro bad
    refine ⟨1, [], ?_, by simp [bill, bad]⟩
    have len := Hello.length
    cases eq : bytes with
    | nil => simp [eq] at len
    | cons b bs =>
      exact .stop (errored (n := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) bad (by omega))

#print axioms fastest
#print axioms earliest

end FormLang.Architecture.ServiceResidentWitnessElf.Hello
