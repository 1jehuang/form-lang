import FormLang.Architecture.ServiceResidentEnrollStream

/-! Header recovery in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResident.Raw

private theorem splitWindow (d : Status) (n m : Nat) :
    window d 0 (n + m) = window d 0 n ++ window d n m := by
  simp only [window, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.zero_add]

theorem heard {h : Header} {d : Status} (valid : h.Valid)
    (first : window d 0 8 = putLE 8 h.nonce) (src : Follows d 8 (payload h)) :
    window d 0 h.bytes.length = h.bytes := by
  have bytes : h.bytes = putLE 8 h.nonce ++ Traffic.stream false (payload h) := by
    rw [serial valid]
    simp only [Header.bytes, records, Traffic.stream_append, Traffic.receive_stream,
      Traffic.send_stream, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
  unfold Follows at src
  rw [bytes, List.length_append, putLE_length, splitWindow, first, ← src]

private theorem decodePrefix {h : Header} {d : Status} {n : Nat} (valid : h.Valid)
    (eq : window d 0 h.bytes.length = h.bytes) (le : h.bytes.length ≤ n) :
    readHeader (window d 0 n) = some (h, window d h.bytes.length (n - h.bytes.length)) := by
  apply readHeader_iff.mpr
  refine ⟨valid, ?_⟩
  have split := splitWindow d h.bytes.length (n - h.bytes.length)
  rw [Nat.add_sub_of_le le, eq] at split
  exact split

theorem same_header {h g : Header} {d : Status} (valid : h.Valid) (other : g.Valid)
    (left : window d 0 h.bytes.length = h.bytes)
    (right : window d 0 g.bytes.length = g.bytes) : h = g := by
  have a := decodePrefix valid left (Nat.le_max_left _ g.bytes.length)
  have b := decodePrefix other right (Nat.le_max_right h.bytes.length _)
  exact congrArg Prod.fst (Option.some.inj (a.symm.trans b))

#print axioms heard
#print axioms same_header

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
