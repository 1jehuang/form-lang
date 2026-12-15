import FormLang.Architecture.ServicePilotInvokeSafety

namespace FormLang.Architecture.ServicePilotTickSuffix
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)

variable {p pc q k n : Nat} {x y z : XSt}

theorem append (h : ServicePilotLiveDecode.Trace p x pc y k)
    (r : ServicePilotLiveDecode.Trace pc y q z n) :
    ServicePilotLiveDecode.Trace p x q z (k+n) := by
  induction h with
  | done => simpa using r
  | step lo pos hi d f _ ih =>
    rw [Nat.succ_add]
    exact .step lo pos hi d f (ih r)

theorem take (left : ServicePilotLiveDecode.Trace p x pc y k)
    (right : ServicePilotLiveDecode.Trace p x q z n) (le : k ≤ n) :
    ∃ l, k+l = n ∧ ServicePilotLiveDecode.Trace pc y q z l := by
  induction left generalizing n with
  | done => exact ⟨_, Nat.zero_add _, right⟩
  | step _ _ _ d f _ ih =>
    cases right with
    | done => exact False.elim (Nat.not_succ_le_zero _ le)
    | step _ _ _ d' f' tail =>
      cases Option.some.inj (d.symm.trans d')
      cases Int.ofNat_inj.mp (Option.some.inj (f.symm.trans f'))
      obtain ⟨l, eq, rest⟩ := ih tail (Nat.le_of_succ_le_succ le)
      exact ⟨l, by rw [Nat.succ_add, eq], rest⟩

theorem ended (full : ServicePilotLiveDecode.Trace p x q z n) (ret : decodeAt (bytes z) q = some (.ret,1))
    (other : ServicePilotLiveDecode.Trace p x pc y k) : k ≤ n := by
  rcases Nat.le_total k n with h | h
  · exact h
  obtain ⟨l, eq, rest⟩ := take full other h
  cases rest with
  | done => exact Nat.le_of_eq eq.symm
  | step _ _ _ d f _ =>
    cases Option.some.inj (ret.symm.trans d)
    contradiction

theorem remainder {ram s prev q next b u out m}
    (call : SafeCall ram s prev q next b u z out m)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (ServicePilotCallWarm.post (entryState s prev q u)) pc y k) :
    ∃ n, k+n = m ∧ ServicePilotLiveDecode.Trace pc y 0x2001a1 z n :=
  take seg call.decoded.run.invoke (call.decoded.run.every_prefix seg).bound

end FormLang.Architecture.ServicePilotTickSuffix
