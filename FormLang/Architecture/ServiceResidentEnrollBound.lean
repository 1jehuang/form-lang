import FormLang.Architecture.ServiceResidentEnrollRoute
import FormLang.Architecture.ServiceResidentAbortWork
import FormLang.Architecture.ServiceResidentEnrollOwners

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Projected mask, account bytes and optional READY/nonce response. -/
theorem payload_size {h : Header} (ok : good h) :
    (payload h).length = (if h.enabled = 0 then 2 else 15 + 16*h.accounts.length) ∧
    (payload h).length ≤ 271 ∧ Traffic.idles (payload h) = 0 := by
  have len := Traffic.header_length h
  simp only [Header.bytes, List.length_append, putLE_length] at len
  have ready : "READY".toUTF8.toList.length = 5 := by decide +kernel
  unfold payload
  rw [Traffic.idles_append, Traffic.receive_fixed]
  rcases ok with valid | ⟨_, _, off, empty⟩
  · have cap := size (m := h.enabled) (i := 0) (ps := h.accounts) (by rw [initial, valid.ids])
    rw [ite_eq_right valid.enabled, Traffic.send_fixed]
    simp only [ite_eq_right valid.enabled, List.length_append,
      Traffic.receive, Traffic.send, List.length_map, ready, putLE_length]
    exact ⟨by omega, by omega, trivial⟩
  · simp [off, empty, Traffic.receive, putLE_length, Traffic.idles]

/-- Count status reads, including a possible failing poll, not hardware cycles. -/
theorem bounds {st i h j pass ys} (ok : good h)
    (w : Traffic.Walk st i (payload h) j pass ys) :
    i + ys.length + (if pass then 0 else 1) ≤ j ∧ j ≤ i + (payload h).length * 1000000 := by
  obtain ⟨_, _, _, _, _, low⟩ := ServiceResident.Abort.cost w
  obtain ⟨_, run, _, high⟩ := Traffic.bounded_walk st i (payload_size ok).2.2
  exact ⟨low, by rw [(w.unique run).1]; exact high⟩

#print axioms payload_size
#print axioms bounds

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
