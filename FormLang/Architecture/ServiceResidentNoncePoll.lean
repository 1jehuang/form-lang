import FormLang.Architecture.ServiceResidentAbortCause

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServicePilotWirePoll (Status)
open Traffic

theorem fixedSuccess {s : Status} {i j : Nat} {op : Traffic.Op} (fixed : op.waits = false) (p : Poll s i op j true) :
    ∃ n < 1000000, j = i+n+1 ∧ Quiet s op.transmit i n ∧ Ready s op.transmit (i+n) := by
  apply Classical.byContradiction
  intro noHit
  have quiet : ∀ n ≤ 1000000, Quiet s op.transmit i n := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro lt
      have q := ih (Nat.le_of_lt lt)
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with earlier | rfl
      · exact q k earlier
      · have clean : s (i+k) &&& 0x1e = 0 := by
          apply Classical.byContradiction
          intro bad
          cases (p.unique (errored q bad fun _ => lt)).2
        refine ⟨clean, Classical.byContradiction fun miss => ?_⟩
        have hit : Ready s op.transmit (i+k) := ⟨clean, miss⟩
        exact noHit ⟨k, lt, (p.unique (ready q hit fun _ => lt)).1, q, hit⟩
  cases (p.unique (timeout fixed (quiet _ (Nat.le_refl _)))).2

theorem fixedFailure {s : Status} {i j : Nat} {op : Traffic.Op} (fixed : op.waits = false) (p : Poll s i op j false) :
    (j = i+1000000 ∧ Quiet s op.transmit i 1000000 ∧ s (j-1) &&& 0x1e = 0) ∨
    ∃ n < 1000000, j = i+n+1 ∧ Quiet s op.transmit i n ∧ s (j-1) &&& 0x1e ≠ 0 := by
  rcases (ServiceResident.Abort.cause fixed).mp p with
    ⟨eq, q⟩ | ⟨n, lt, eq, q, bad⟩
  · refine .inl ⟨eq, q, ?_⟩
    rw [show j-1 = i+999999 by omega]
    exact (q 999999 (by omega)).1
  · refine .inr ⟨n, lt, eq, q, ?_⟩
    rw [show j-1 = i+n by omega]
    exact bad

theorem success {s : Status} {i j : Nat} {v : UInt8} (p : Poll s i (.rx v) j true) :
    ∃ n < 1000000, j = i+n+1 ∧ Quiet s false i n ∧ Ready s false (i+n) :=
  fixedSuccess rfl p

theorem failure {s : Status} {i j : Nat} {v : UInt8} (p : Poll s i (.rx v) j false) :
    (j = i+1000000 ∧ Quiet s false i 1000000 ∧ s (j-1) &&& 0x1e = 0) ∨
    ∃ n < 1000000, j = i+n+1 ∧ Quiet s false i n ∧ s (j-1) &&& 0x1e ≠ 0 :=
  fixedFailure rfl p

#print axioms success
#print axioms failure

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
