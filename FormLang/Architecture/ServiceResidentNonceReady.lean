import FormLang.Architecture.ServiceResidentHelloDefs
import FormLang.Sys.KResidentFraming

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce

private theorem firstReady (ops : List Traffic.Op) (i : Nat) :
    Traffic.Walk (fun _ => 0x21) i ops (i + ops.length) true ops := by
  induction ops generalizing i with
  | nil => exact .done i
  | cons op ops ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm i ops.length 1]
    refine .move (j := i + 1) ?_ (ih (i + 1))
    apply Traffic.ready (n := 0) (i := i)
    · exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    · simp only [Traffic.Ready]
      cases op.transmit <;> decide
    · intro; decide

/-- The projected input begins with the eight little-endian nonce bytes. -/
theorem now (n : Nat) :
    Traffic.Walk (fun _ => 0x21) 0 (Traffic.send Hello.bytes) 7 true (Traffic.send Hello.bytes) ∧
    Traffic.Walk (fun _ => 0x21) 7 (Traffic.receive (Sys.KResident.putLE 8 n)) 15 true
      (Traffic.receive (Sys.KResident.putLE 8 n)) := by
  constructor
  · have len : Hello.bytes.length = 7 := by decide +kernel
    simpa only [Traffic.send, List.length_map, len] using firstReady (Traffic.send Hello.bytes) 0
  simpa only [Traffic.receive, List.length_map, Sys.KResident.putLE_length] using
    firstReady (Traffic.receive (Sys.KResident.putLE 8 n)) 7

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
