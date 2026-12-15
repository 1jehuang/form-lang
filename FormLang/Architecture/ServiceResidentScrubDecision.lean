import FormLang.Architecture.ServiceResidentScrubClassify

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

theorem equal_miss {b : ByteArray} {rd : Reader} {ws : List Nat} {s : Span} {i : Nat}
    {pre rest : List Nat} (h : check b) (c : Bool)
    (order : reads b = pre ++ s.visits ++ rest) (ok : ∀ a ∈ pre, rd ws a = some 0)
    (bad : Miss rd ws s i) :
    observe b c (rd ws) = (rd ws (s.base + 8*i)).map (fun _ => 0x12) := by
  rw [observe, decoded h, order, List.append_assoc, scan_prefix _ _ _ ok, bad.scan_eq rest]
  cases rd ws (s.base + 8*i) <;> rfl

theorem equal_good {b : ByteArray} {rd : Reader} {ws : List Nat}
    (h : check b) (c : Bool) (ok : ∀ s ∈ ranges, Matches rd ws s) :
    observe b c (rd ws) = some (codeFor c) := by
  have good : (scan (rd ws) (reads b)).equal = some true := by
    apply (scan_iff _ _).mpr
    rw [reads, decoded h]
    intro p hp
    obtain ⟨s, hs, hp⟩ := List.mem_flatMap.mp hp
    exact ok s hs p hp
  rw [observe, decoded h, good]
  rfl

#print axioms equal_miss
#print axioms equal_good
end FormLang.Architecture.ServiceResidentWipe.Scrub
