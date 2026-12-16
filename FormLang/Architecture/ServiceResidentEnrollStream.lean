import FormLang.Architecture.ServiceResidentEnrollRow
import FormLang.Architecture.ServiceResidentEnrollBound
import FormLang.Architecture.ServiceResidentEnrollInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

theorem serial {h : Header} (v : h.Valid) :
    payload h = Traffic.receive (putLE 2 h.enabled) ++ records h.accounts ++
      Traffic.send (marker ++ putLE 8 h.nonce) := by
  simp only [payload, ite_eq_right v.enabled, records, Traffic.receive, List.map_append, marker]

theorem exact_stream {h : Header} (v : h.Valid) :
    (Traffic.stream false (payload h)).length = 2 + 16*h.accounts.length ∧
    Traffic.stream true (payload h) = marker ++ putLE 8 h.nonce := by
  have len := Traffic.header_length h
  simp only [Header.bytes, List.length_append, putLE_length] at len
  rw [serial v]
  simp only [records, Traffic.stream_append, Traffic.receive_stream, Traffic.send_stream,
    Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, List.length_append,
    putLE_length, and_true]
  omega

theorem all_ops {st i j ops ys} (w : Traffic.Walk st i ops j true ys) : ys = ops := by
  induction ops generalizing i ys with
  | nil => cases w; rfl
  | cons op ops ih =>
    cases w with
    | move _ tail => exact congrArg (List.cons op) (ih tail)

theorem cut_ops {st i j ops ys} (w : Traffic.Walk st i ops j false ys) :
    ∃ op more, ops = ys ++ op :: more := by
  obtain ⟨_, op, more, eq, _⟩ := w.failed
  exact ⟨op, more, eq⟩

#print axioms serial
#print axioms exact_stream
#print axioms all_ops
#print axioms cut_ops

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
