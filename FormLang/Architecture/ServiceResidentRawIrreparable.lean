import FormLang.Architecture.ServiceResidentRawRun

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem rejectPrefix {ram x f h input output bs rs es s y k}
    (p : Online ram x f h input output bs rs es s y k) (suffix : Bytes)
    (reject : ∀ fuel rev, loop h fuel s suffix rev = none) :
    oracle (h.bytes ++ (input ++ suffix)) = none := by
  induction p generalizing suffix with
  | start _ valid =>
    have read := (readHeader_iff (rest := suffix)).mpr ⟨valid, rfl⟩
    rw [List.nil_append, oracle, read]
    exact reject _ _
  | @next i _ _ _ _ u _ _ b _ _ _ _ step ih =>
    rw [List.append_assoc i]
    apply ih
    intro fuel rev
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have read := (readTurn_iff (rest := suffix)).mpr ⟨b, step.valid, rfl, rfl⟩
      have nz : b.bytes ++ (play u b).acks h.nonce ++ suffix ≠ [0,0] := by
        intro eq
        rw [eq] at read
        contradiction
      rw [loop, ite_eq_right nz, read]
      exact reject _ _

/-- No RX continuation repairs a rejected command outside the EOF zero-mask case. -/
theorem irreparable {ram x f h status bs es s y k i front ops}
    (c : ResidentPoll.Cursor ram x f h status bs es s y k i front)
    (nonzero : ∀ rest : Bytes, Traffic.stream false ops ++ rest ≠ [0,0])
    (bad : ∀ rest : Bytes, readTurn h s (Traffic.stream false ops ++ rest) = none)
    (tail : Bytes) : oracle (Traffic.stream false (front ++ ops) ++ tail) = none := by
  obtain ⟨_, _, _, p, rx, _⟩ := c.online
  rw [Traffic.stream_append, rx, List.append_assoc, List.append_assoc]
  apply rejectPrefix p
  intro fuel rev
  cases fuel with
  | zero => rfl
  | succ fuel => rw [loop, ite_eq_right (nonzero tail), bad tail]

#print axioms irreparable
end FormLang.Architecture.ServiceResident.Raw
