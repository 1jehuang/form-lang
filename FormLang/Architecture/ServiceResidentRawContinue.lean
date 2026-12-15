import FormLang.Architecture.ServiceResidentRawRun

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem count_bound {ram x f h input output bs rs es s y k}
    (p : Online ram x f h input output bs rs es s y k) : s.count ≤ 16 * bs.length := by
  induction p with
  | start => simp [Header.start]
  | @next _ _ bs _ _ u _ _ b _ _ _ _ turn ih =>
    have := delta turn.valid
    rw [List.length_append, List.length_singleton]
    omega

/-- Extend projected effects from the certified online boundary, preserving
both the prefix and the order of completed status reads. -/
theorem Receipt.more {ram x f status d limit j xs}
    (r : Receipt ram x f status d limit j xs .online) (next : Nat)
    (ge : limit ≤ next) (room : 16*next < 2^64) :
    ∃ k ys tag, Receipt ram x f status d next k (xs ++ ys) tag ∧ j ≤ k := by
  cases r.result with
  | online endAt c eq =>
    obtain ⟨_, _, _, p, _⟩ := c.online
    have bound := count_bound p
    exact extendPrefix c eq r.input (next - limit) (by omega) (by omega)

#print axioms Receipt.more
end FormLang.Architecture.ServiceResident.Raw
