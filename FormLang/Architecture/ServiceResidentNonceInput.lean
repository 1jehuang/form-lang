import FormLang.Architecture.ServiceResidentRawIndex

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce

open ServiceResident.Raw Sys.KResident

private theorem prefix_walk {st i ops j ok ys} (p : Traffic.Walk st i ops j ok ys) :
    (if ok then ys.length = ops.length else ys.length < ops.length) ∧
    ys = ops.take ys.length := by
  induction p with
  | done => simp
  | stop => simp
  | move _ _ ih =>
    exact ⟨by simpa using ih.1, congrArg (List.cons _) ih.2⟩

theorem input {bs : Bytes} {st i j ok ys d}
    (p : Traffic.Walk st i (Traffic.receive bs) j ok ys) (f : Follows d 0 ys) :
    (if ok then ys.length = bs.length else ys.length < bs.length) ∧
    ys = Traffic.receive (bs.take ys.length) ∧ bs.take ys.length = window d 0 ys.length := by
  obtain ⟨len, pre⟩ := prefix_walk p
  simp only [Traffic.receive, List.length_map, ← List.map_take] at len pre
  refine ⟨len, pre, ?_⟩
  have le : ys.length ≤ bs.length := by split at len <;> omega
  change ys = Traffic.receive (bs.take ys.length) at pre
  unfold Follows at f
  rw [pre, Traffic.receive_stream] at f
  simpa [List.length_take, Nat.min_eq_left le] using f

theorem at_byte {d : Nat → UInt8} {n : Nat} (a : Bytes) (b : UInt8) (c : Bytes)
    (eq : window d 0 n = a ++ b::c) : d a.length = b := by
  have h : a.length < (window d 0 n).length := by rw [eq]; simp
  have val : (window d 0 n)[a.length] = b := by
    simp only [eq, List.getElem_append_right (Nat.le_refl _)]
    simp
  simpa [window] using val

#print axioms input
#print axioms at_byte

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
