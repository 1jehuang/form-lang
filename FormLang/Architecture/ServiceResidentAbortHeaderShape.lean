import FormLang.Architecture.ServiceResidentTrafficOrder

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf Traffic Sys.KResident

private theorem greeting_length : "FORM16\n".toUTF8.toList.length = 7 := by decide +kernel

theorem header_shape {h : Sys.KResident.Header} (ok : h.Valid) :
    (Traffic.startup h).length = 30+16*h.accounts.length ∧
    (Traffic.startup h).length ≤ 286 ∧ Traffic.idles (Traffic.startup h) = 0 := by
  have bound : h.accounts.length ≤ 16 := by
    have lim : (owners h.enabled).length ≤ 16 := by
      simpa [owners] using (List.filter_sublist (l := List.range 16)
        (p := fun i => Sys.KReady.Progress.maskFlag h.enabled i != 0)).length_le
    simpa [← ok.ids] using lim
  have ready : "READY".toUTF8.toList.length = 5 := by decide +kernel
  simp only [startup, idles_append, send_fixed, receive_fixed, List.length_append]
  simp only [send, receive, List.length_map, List.length_append, header_length,
    greeting_length, ready, putLE_length]
  exact ⟨by omega, by omega, trivial⟩

private theorem direction (h : Header) (i : Nat) (hi : i < (startup h).length) :
    (startup h)[i].transmit = decide (i < 7 ∨ 17+16*h.accounts.length ≤ i) := by
  simp only [startup, send, receive, List.getElem_append]
  split <;> (try split) <;> simp only [List.getElem_map, Op.transmit]
  all_goals simp only [List.length_append, List.length_map, greeting_length, header_length] at *
  all_goals simp <;> omega

theorem header_split {h : Sys.KResident.Header} {xs op ys}
    (eq : Traffic.startup h = xs ++ op::ys) :
    op.transmit = decide (xs.length < 7 ∨ 17+16*h.accounts.length ≤ xs.length) ∧
    Traffic.stream false xs = h.bytes.take (xs.length-7) ∧
    Traffic.stream true xs = h.ready.take (xs.length - (Traffic.stream false xs).length) := by
  refine ⟨?_, ?_, ?_⟩
  · have d := direction h xs.length (by rw [eq]; simp)
    simp only [eq] at d
    simpa using d
  · have pre : (startup h).take xs.length = xs := by rw [eq, List.take_append_length]
    conv => lhs; rw [← pre]
    have txTake (n : Nat) (bs : Bytes) : (send bs).take n = send (bs.take n) := by
      simp [send]
    have rxTake (n : Nat) (bs : Bytes) : (receive bs).take n = receive (bs.take n) := by
      simp [receive]
    have first : (send "FORM16\n".toUTF8.toList).length = 7 := by
      rw [send, List.length_map, greeting_length]
    simp only [startup, List.take_append, txTake, rxTake, first, stream_append,
      send_stream, receive_stream, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.append_nil]
  · have tx : stream true (startup h) = h.ready := by
      have markers : "FORM16\nREADY".toUTF8.toList =
          "FORM16\n".toUTF8.toList ++ "READY".toUTF8.toList := by decide +kernel
      rw [Header.ready, markers]
      simp [startup, stream_append, send_stream, receive_stream]
    rw [← tx, eq, stream_append, Traffic.length xs, Nat.add_sub_cancel_left,
      List.take_append_length]

end FormLang.Architecture.ServiceResident.Abort
