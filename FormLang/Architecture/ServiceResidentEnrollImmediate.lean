import FormLang.Architecture.ServiceResidentEnrollStream

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)


private theorem readyWalk (ops : List Traffic.Op) (i : Nat) :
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

theorem immediate {h : Header} (valid : h.Valid) :
    Traffic.Walk (fun _ => 0x21) 15 (payload h) (30 + 16*h.accounts.length) true (payload h) := by
  have w := readyWalk (payload h) 15
  have size : marker.length = 5 := by decide +kernel
  rw [Traffic.length, (exact_stream valid).1, (exact_stream valid).2, List.length_append,
    size, putLE_length] at w
  rw [show 30 + 16*h.accounts.length = 15 + (2 + 16*h.accounts.length + (5 + 8)) by omega]
  exact w

theorem follows {h : Header} {d : Status} (valid : h.Valid)
    (src : ServiceResident.Raw.window d 0 h.bytes.length = h.bytes) :
    ServiceResident.Raw.Follows d 8 (payload h) := by
  have full : ServiceResident.Raw.Follows d 0 (Traffic.receive (putLE 8 h.nonce) ++ payload h) := by
    apply ServiceResident.Raw.follows (n := h.bytes.length) (tail := [])
    rw [src, payload, ite_eq_right valid.enabled]
    simp only [Traffic.stream_append, Traffic.receive_stream, Traffic.send_stream,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, Header.bytes, List.append_assoc]
  simpa only [Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte, putLE_length] using (split_input full).2

#print axioms immediate
#print axioms follows

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
