import FormLang.Architecture.ServicePilotBootWindow

/-! Bounds for the specified guest, reset and dispatch slices only, not elapsed time. -/
namespace FormLang.Architecture.ServicePilotTickWork
open Sys.KService Sys.KServiceMailbox
open ServicePilotBootWindow (inputsOf outputsOf port resources)
open ServicePilotHistory (bytes expected)
open ServicePilotMailExamples (boot embedded)
open ServicePilotMailbox (ordered admission)

theorem bounds (es : List Event) :
    (inputsOf es).length ≤ 10 ∧ bytes (inputsOf es) ≤ 772 ∧
    (∀ q ∈ inputsOf es, q.code.length ≤ 256) ∧ (inputsOf es).map expected = outputsOf es := by
  obtain ⟨count, size⟩ := resources es
  refine ⟨count, size, ?_, ?_⟩
  · intro q h
    rcases List.mem_append.mp h with a | a
    · exact (admission boot embedded).small q a
    · exact (admission port es).small q a
  · rw [inputsOf, List.map_append, outputsOf, (ordered boot embedded).2, (ordered port es).2]

private theorem bytes_append (as bs : List Request) :
    bytes (as ++ bs) = bytes as + bytes bs := by
  rw [bytes, List.map_append, List.sum_append]; rfl

theorem cost {es : List Event} {as bs : List Request} (pick : inputsOf es = as ++ bs)
    (n d : Nat) (work : n ≤ 95 * bytes as + 78 * as.length) (dispatches : d ≤ 2 * as.length) :
    n + 11283 * (1 + as.length) + 21 * d ≤ 198653 ∧ d ≤ 20 ∧ as.length ≤ 10 := by
  obtain ⟨count, size⟩ := resources es
  rw [pick, List.length_append] at count
  rw [pick, bytes_append] at size
  omega

/-- Charge the pending guest and both dispatches to the next admitted request. -/
theorem interrupted {es : List Event} {as bs : List Request} {q : Request}
    (pick : inputsOf es = as ++ q :: bs) (n d k : Nat)
    (work : n ≤ 95 * bytes as + 78 * as.length) (dispatches : d ≤ 2 * as.length)
    (pending : k + 3 ≤ 95 * q.code.length + 78) :
    n + (k + 1) + 11283 * (1 + as.length) + 21 * (d + 2) ≤ 198653 := by
  have next : inputsOf es = (as ++ [q]) ++ bs := by rw [List.append_assoc]; exact pick
  have guest : n + (k + 1) ≤ 95 * bytes (as ++ [q]) + 78 * (as ++ [q]).length := by
    rw [bytes_append, show bytes [q] = q.code.length by simp [bytes], List.length_append,
      List.length_singleton]
    omega
  have total := (cost next _ (d + 2) guest (by rw [List.length_append, List.length_singleton]; omega)).1
  rw [List.length_append, List.length_singleton] at total
  omega

end FormLang.Architecture.ServicePilotTickWork
