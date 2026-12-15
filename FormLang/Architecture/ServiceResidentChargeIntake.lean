import FormLang.Architecture.ServiceResidentRaw

/-! Batch exclusion on the resident RX projection only. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

variable {h : Header} {s : State} {b : Batch} {status : ServicePilotWirePoll.Status}
  {i j m lane len : Nat} {xs ops : List Traffic.Op} {pass : Bool} {ps : List (Nat × Bytes)}

private theorem extendRead {a rest : Bytes} (tail : Bytes)
    (read : readBatch h s a = some (b, rest)) :
    readBatch h s (a ++ tail) = some (b, rest ++ tail) := by
  obtain ⟨valid, rfl⟩ := readBatch_iff.mp read
  exact readBatch_iff.mpr ⟨valid, List.append_assoc ..⟩

private theorem rejectPrefix (run : Traffic.Walk status i ops j pass xs)
    (reject : readBatch h s (Traffic.stream false ops) = none) :
    readBatch h s (Traffic.stream false xs) = none := by
  have prefixEq : ∃ tail, ops = xs ++ tail := by
    clear reject
    induction run with
    | done => exact ⟨[], rfl⟩
    | stop => exact ⟨_, rfl⟩
    | move _ _ ih =>
      obtain ⟨tail, rfl⟩ := ih
      exact ⟨tail, rfl⟩
  obtain ⟨tail, rfl⟩ := prefixEq
  rw [Traffic.stream_append] at reject
  cases eq : readBatch h s (Traffic.stream false xs) with
  | none => rfl
  | some p =>
    obtain ⟨b, rest⟩ := p
    rw [extendRead _ eq] at reject
    contradiction

theorem intake (ok : Batch.Valid h s b)
    (fail : Traffic.Walk status i (Traffic.intake b) j false xs) :
    readBatch h s (Traffic.stream false xs) = none := by
  obtain ⟨_, op, tail, split, _, _⟩ := fail.failed
  obtain ⟨rx, tx, _⟩ := Traffic.intake_exact b
  have shorter : (Traffic.stream false xs).length < b.bytes.length := by
    have full := Traffic.length (Traffic.intake b)
    rw [rx, tx, split, List.length_append, List.length_cons, List.length_nil] at full
    have := Traffic.length xs
    omega
  rw [split, Traffic.stream_append] at rx
  cases eq : readBatch h s (Traffic.stream false xs) with
  | none => rfl
  | some p =>
    obtain ⟨other, rest⟩ := p
    have ext := extendRead (Traffic.stream false (op :: tail)) eq
    have full : readBatch h s b.bytes = some (b, []) :=
      readBatch_iff.mpr ⟨ok, (List.append_nil _).symm⟩
    rw [rx, full] at ext
    have same : b = other := congrArg Prod.fst (Option.some.inj ext)
    subst other
    rw [(readBatch_iff.mp eq).2, List.length_append] at shorter
    omega

theorem mask (fit : m < 2^16) (off : m &&& h.enabled ≠ m)
    (run : Traffic.Walk status i (Raw.masked m) j pass xs) :
    readBatch h s (Traffic.stream false xs) = none := by
  apply rejectPrefix run
  rw [Raw.mask_rx]
  simpa only [List.append_nil] using Raw.outside fit off s []

theorem size (bad : Raw.Oversize h m ps lane len)
    (run : Traffic.Walk status i (Raw.wide m ps len) j pass xs) :
    readBatch h s (Traffic.stream false xs) = none := by
  apply rejectPrefix run
  rw [Raw.wide_rx]
  simpa only [List.append_nil] using bad.none s []

theorem drain (h : Header) (run : Traffic.Walk status i (Abort.drain s) j pass xs) :
    readBatch h s (Traffic.stream false xs) = none := by
  apply rejectPrefix run
  rw [Raw.drain_rx]
  rfl

#print axioms intake
#print axioms mask
#print axioms size
#print axioms drain
end FormLang.Architecture.ServiceResident.Charge
