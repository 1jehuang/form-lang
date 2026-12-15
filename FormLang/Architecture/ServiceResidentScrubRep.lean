import FormLang.Architecture.ServiceResidentScrubCore

/-! Forward REP paths count one projected step per visited qword. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

variable {pc a n : Nat} {rd : Reader} {r : Regs} {ws ps : List Nat}

theorem scas_first {v : Nat} (zero : r 0 = 0) (safe : a+8*(n+1) < 2^64)
    (read : rd ws a = some v) :
    act rd .scas 3 (core pc (indexed r a (n+1)) ws ps) =
      some ⟨if n = 0 ∨ v ≠ 0 then pc+3 else pc, indexed r (a+8) n,
        v == 0, false, false, ws, a::ps, none⟩ := by
  have cursor : a+8 < 2^64 := by omega
  have count : n+1 < 2^64 := by omega
  simp [act, rep, core, show indexed r a (n+1) 1 = n+1 from rfl,
    show indexed r a (n+1) 7 = a from rfl, indexed_zero, zero, cursor, count,
    indexed_eq, read, guard]

theorem repeat_first (test : Bool) (zero : r 0 = 0) (safe : a+8*(n+1) < 2^64)
    (hit : test = true → rd ws a = some 0) :
    act rd (if test then .scas else .stos) 3 (core pc (indexed r a (n+1)) ws ps) =
      some (core (if n = 0 then pc+3 else pc) (indexed r (a+8) n)
        (if test then ws else a::ws) (if test then a::ps else ps)) := by
  cases test with
  | true => simpa [core] using scas_first (pc := pc) (ps := ps) zero safe (hit rfl)
  | false =>
    have cursor : a+8 < 2^64 := by omega
    have count : n+1 < 2^64 := by omega
    simp [act, rep, core, show indexed r a (n+1) 1 = n+1 from rfl,
      show indexed r a (n+1) 7 = a from rfl, indexed_zero, zero, cursor, count,
      indexed_eq, guard]

theorem repeat_ok (test : Bool)
    (site : ∀ {m}, Text m → fetch m pc = some ((if test then .scas else .stos),3))
    (zero : r 0 = 0) (pos : 0 < n) (safe : a+8*n < 2^64)
    (hit : test = true → ∀ p ∈ (Span.mk a n).visits, rd ws p = some 0) :
    Path rd (core pc (indexed r a n) ws ps)
      (core (pc+3) (indexed r (a+8*n) 0) (if test then ws else spanRev a n ws)
        (if test then spanRev a n ps else ps)) n := by
  induction n generalizing a ws ps with
  | zero => omega
  | succ n ih =>
    rw [visits_succ] at hit
    refine .step site (repeat_first test zero safe (fun t => hit t a (by simp))) ?_
    rw [span_succ, span_succ, show a+8*(n+1) = a+8+8*n by omega]
    by_cases last : n = 0
    · subst n
      simpa [spanRev, Span.visits] using (Path.refl (rd := rd)
        (core (pc+3) (indexed r (a+8) 0) (if test then ws else a::ws)
          (if test then a::ps else ps)))
    rw [ite_eq_right last]
    have tail := ih (a := a+8) (ws := if test then ws else a::ws)
      (ps := if test then a::ps else ps) (by omega) (by omega) (by
        intro t p hp
        rw [ite_eq_left t]
        exact hit t p (List.mem_cons_of_mem _ hp))
    cases test <;> exact tail

#print axioms scas_first
#print axioms repeat_first
#print axioms repeat_ok
end FormLang.Architecture.ServiceResidentWipe.Scrub
