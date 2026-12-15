import FormLang.Architecture.ServiceResidentRaw

namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

private theorem rxPrefix {status i ops j pass xs} (run : Traffic.Walk status i ops j pass xs) :
    ∃ tail, Traffic.stream false ops = Traffic.stream false xs ++ tail := by
  have pre : xs <+: ops := by
    induction run with
    | done => exact ⟨[], rfl⟩
    | stop => exact ⟨_, rfl⟩
    | move _ _ ih =>
      obtain ⟨tail, rfl⟩ := ih
      exact ⟨tail, rfl⟩
  obtain ⟨ys, rfl⟩ := pre
  exact ⟨_, Traffic.stream_append ..⟩

/-- An interrupted startup can receive the entire header before READY finishes,
    but its resident RX projection never includes a byte beyond that header. -/
theorem opening {x status j xs} (head : Raw.Head x status j xs) :
    readHeader (Traffic.stream false xs) = none ∨
      ∃ h, readHeader (Traffic.stream false xs) = some (h, []) := by
  cases dec : readHeader (Traffic.stream false xs) with
  | none => exact .inl rfl
  | some pair =>
    obtain ⟨h, rest⟩ := pair
    obtain ⟨valid, bytes⟩ := readHeader_iff.mp dec
    have extend (tail : Bytes) :
        readHeader (Traffic.stream false xs ++ tail) = some (h, rest ++ tail) :=
      readHeader_iff.mpr ⟨valid, by rw [bytes, List.append_assoc]⟩
    cases head with
    | malformed fit run _ _ _ _ =>
      obtain ⟨tail, eq⟩ := rxPrefix run
      have full := extend tail
      rw [← eq] at full
      simp [Raw.greet, Traffic.stream_append, Traffic.send_stream, Traffic.receive_stream] at full
      rw [← List.append_nil (Raw.short _), Raw.noHeader fit] at full
      contradiction
    | @interrupted a ok m _ =>
      obtain ⟨tail, eq⟩ := rxPrefix m.run
      have full := extend tail
      rw [← eq] at full
      simp [Traffic.startup, Traffic.stream_append, Traffic.send_stream, Traffic.receive_stream] at full
      have complete : readHeader a.bytes = some (a, []) :=
        readHeader_iff.mpr ⟨ok, by simp⟩
      rw [complete] at full
      have empty := (List.append_eq_nil_iff.mp (congrArg Prod.snd (Option.some.inj full.symm))).1
      exact .inr ⟨h, by rw [empty]⟩

#print axioms opening
end FormLang.Architecture.ServiceResident.Charge
