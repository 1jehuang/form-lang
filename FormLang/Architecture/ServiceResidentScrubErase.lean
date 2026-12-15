import FormLang.Architecture.ServiceResidentWipe

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

theorem erase_append (xs ys : List Nat) (m : Bytes) :
    erase (xs ++ ys) m = erase ys (erase xs m) := by
  simp only [erase, List.foldl_append]

theorem visits_succ (a n : Nat) :
    (Span.mk a (n+1)).visits = a :: (Span.mk (a+8) n).visits := by
  simp only [Span.visits, List.range_succ_eq_map, List.map_cons, Nat.mul_zero,
    Nat.add_zero, List.map_map, List.cons.injEq, true_and]
  apply congrArg (fun f => (List.range n).map f)
  funext i
  simp only [Function.comp_apply, Nat.mul_succ]
  omega

theorem wiped {b} (h : check b) (m : Bytes) (s : Span) (hs : s ∈ ranges)
    (p : Nat) (mem : p ∈ s.visits) : memory (wipe b m) p = some 0 := by
  have ok : (scan (memory (wipe b m)) (reads b)).equal = some true := by
    rw [verified h]
  apply (scan_iff _ _).mp ok p
  rw [reads, decoded h]
  exact List.mem_flatMap.mpr ⟨s, hs, mem⟩

private theorem store_runs (x y z : Span) (m : Bytes) :
    erase (targets [⟨0x101128,1⟩, ⟨0x101130,1⟩, ⟨0x1010c4,1⟩, x,y,z]) m =
      erase z.visits (erase y.visits (erase x.visits (erase [0x101128,0x101130,0x1010c4] m))) := by
  simp only [targets, List.flatMap_cons, List.flatMap_nil, List.append_nil, erase_append]
  rfl

theorem finish_store {b} (h : check b) (m : Bytes) :
    let next a n z := erase (Span.mk a n).visits z
    next 0x111000 6656 (next 0x107000 3072 (next 0x600000 512
      (erase [0x101128,0x101130,0x1010c4] m))) = wipe b m := by
  rw [wipe, writes, decoded h]
  exact (store_runs ⟨0x600000,512⟩ ⟨0x107000,3072⟩ ⟨0x111000,6656⟩ m).symm

end FormLang.Architecture.ServiceResidentWipe.Scrub
