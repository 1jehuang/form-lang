import FormLang.Architecture.ServiceResidentHelloBill
import FormLang.Architecture.ServiceResidentHelloByte

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

/-- Assert TX readiness only on the final sample of each of the first `n` blocks. -/
private def late (n : Nat) : ServicePilotWirePoll.Status := fun j =>
  if j < n * 1000000 ∧ j % 1000000 = 999999 then 0x20 else 0

private theorem lastReady (b : UInt8) {i n : Nat} (lt : i < n) :
    Traffic.Poll (late n) (i * 1000000) (.tx b) ((i+1) * 1000000) true := by
  rw [show (i+1) * 1000000 = i * 1000000 + 999999 + 1 by omega]
  apply Traffic.ready (n := 999999)
  · intro k hk
    have miss : late n (i * 1000000 + k) = 0 := ite_eq_right (by omega)
    rw [miss, Traffic.Op.transmit]
    decide
  · unfold Traffic.Ready
    have hit : late n (i * 1000000 + 999999) = 0x20 := ite_eq_left (by omega)
    rw [hit, Traffic.Op.transmit]
    decide
  · intro; decide

private theorem prependLate (bs : List UInt8) {i n j pass ops moved}
    (count : i + bs.length = n)
    (tail : Traffic.Walk (late n) (n * 1000000) ops j pass moved) :
    Traffic.Walk (late n) (i * 1000000) (Traffic.send bs ++ ops) j pass
      (Traffic.send bs ++ moved) := by
  induction bs generalizing i with
  | nil => simp at count; subst i; exact tail
  | cons b bs ih =>
    rw [List.length_cons] at count
    exact .move (lastReady b (by omega)) (ih (i := i+1) (by omega))

theorem sharp :
    (∃ st, Traffic.Walk st 0 (Traffic.send bytes) 7000000 true (Traffic.send bytes) ∧
      bill st 7000000 true (Traffic.send bytes).length = 56000042) ∧
    (∃ st xs, Traffic.Walk st 0 (Traffic.send bytes) 7000000 false xs ∧
      bill st 7000000 false xs.length = 56000040) := by
  constructor
  · refine ⟨late 7, ?_, ?_⟩
    · simpa only [List.append_nil] using prependLate bytes (i := 0) (n := 7)
        (by rw [length]) (.done _)
    · rw [Traffic.send, List.length_map, length]; rfl
  · have stop : Traffic.Walk (late 6) 6000000 (Traffic.send (bytes.drop 6)) 7000000 false [] := by
      have len : (bytes.drop 6).length = 1 := by rw [List.length_drop, length]
      cases eq : bytes.drop 6 with
      | nil => rw [eq] at len; contradiction
      | cons b bs =>
        apply Traffic.Walk.stop
        apply Traffic.timeout rfl
        intro k _
        have silent : late 6 (6000000 + k) = 0 := ite_eq_right (by omega)
        rw [silent, Traffic.Op.transmit]
        decide
    have six : (bytes.take 6).length = 6 := by rw [List.length_take, length]; decide
    refine ⟨late 6, Traffic.send (bytes.take 6), ?_, ?_⟩
    · have path := prependLate (bytes.take 6) (i := 0) (n := 6) (by rw [six]) stop
      rw [List.append_nil, Traffic.send, Traffic.send, ← List.map_append, List.take_append_drop] at path
      exact path
    · rw [Traffic.send, List.length_map, six]; rfl

#print axioms sharp

end FormLang.Architecture.ServiceResidentWitnessElf.Hello
