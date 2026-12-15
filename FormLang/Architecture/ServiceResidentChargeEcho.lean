import FormLang.Architecture.ServiceResidentRaw

/-! Resident RX projection at and before the rejected echo. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

theorem full {h s b wire pre e post bad} (w : Abort.Wire h s b wire pre e post bad)
    (len : 17 ≤ bad.length) :
    ∃ a, Traffic.stream false (Abort.ops h s b wire) =
      b.bytes ++ (pre.flatMap (Entry.ack h.nonce) ++ a) ∧
      ∀ rest, a ≠ e.ack h.nonce ++ rest := by
  refine ⟨Traffic.attempted h.nonce e bad, w.rx.trans (List.append_assoc ..), ?_⟩
  simpa only [List.append_nil] using (Raw.attempted w.miss len).2.2.1 []

theorem during {h s b wire pre e post bad seen next left}
    (w : Abort.Wire h s b wire pre e post bad) (len : 17 ≤ bad.length)
    (cut : Traffic.attempted h.nonce e bad = seen ++ next :: left) :
    ∃ a, Traffic.stream false (Traffic.intake b ++ Traffic.exchange h.nonce pre ++
      Traffic.send (e.bytes h.nonce) ++ Traffic.receive seen) =
      b.bytes ++ (pre.flatMap (Entry.ack h.nonce) ++ a) ∧
      ∀ rest, a ≠ e.ack h.nonce ++ rest := by
  refine ⟨seen, ?_, ?_⟩
  · simp [Traffic.stream_append, (Traffic.intake_exact b).1,
      (Traffic.exchange_exact h.nonce pre).1, Traffic.send_stream, Traffic.receive_stream]
  · intro rest eq
    have sizes := (Raw.attempted w.miss len).1
    rw [cut, eq, List.length_append, List.length_append, List.length_cons, (e.length h.nonce).1] at sizes
    omega

#print axioms full
#print axioms during
end FormLang.Architecture.ServiceResident.Charge
