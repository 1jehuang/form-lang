import FormLang.Architecture.ServicePlatformRouteStep

/-! Guard replay cuts and the frame outside register six. -/
namespace FormLang.Architecture.ServicePlatformRouteCuts
open BootSerialReturn (S)
open BootByteWalk ServicePlatformRouteStep

variable {m : Bytes} {s t : S} {n : Nat}

theorem split (p : Path m s t n) (i : Nat) (hi : i ≤ n) :
    ∃ u, Path m s u i ∧ Path m u t (n-i) := by
  induction i generalizing s n with
  | zero => exact ⟨s, .refl _, p⟩
  | succ i ih =>
    cases p with
    | refl => omega
    | step h tail =>
      obtain ⟨u, a, b⟩ := ih tail (Nat.le_of_succ_le_succ hi)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨u, .step h a, b⟩

theorem unique (p : Path m s t n) {u} (q : Path m s u n) : t = u :=
  Option.some.inj ((replay.mpr p).symm.trans (replay.mpr q))

/-- Loads may update register six without changing memory. -/
theorem frame (p : Path m s t n) :
    t.x.m.mem = s.x.m.mem ∧ t.x.df = s.x.df ∧
    (∀ i, i ≠ 6 → t.x.r i = s.x.r i) ∧ t.reads = s.reads ∧ t.log = s.log := by
  induction p with
  | refl => exact ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  | @step s t op len n _ _ ih =>
    obtain ⟨mem, df, reg, reads, log⟩ := ih
    refine ⟨mem.trans ?_, df.trans ?_, fun i hi => (reg i hi).trans ?_,
      reads.trans ?_, log.trans ?_⟩ <;> cases op <;> first | rfl | simp [act, hi]

theorem enter_path {x} (h : enter m x = some t) :
    (Path m (beginAt x) t 11 ∨ Path m (beginAt x) t 13) ∧ t.pc = 0x1003cc := by
  simp only [enter, bind, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, rest⟩ := h
  split at rest <;> simp only [Option.bind_eq_some_iff] at rest <;>
    obtain ⟨u, hu, _, pc, eq⟩ := rest <;>
    simp [guard] at pc <;> cases Option.some.inj eq
  · exact ⟨Or.inr ((replay.mp hs).trans (replay.mp hu)), pc⟩
  · cases Option.some.inj hu
    exact ⟨Or.inl (replay.mp hs), pc⟩

theorem reads {x} (h : enter m x = some t) : t.reads = 0 := by
  rcases (enter_path h).1 with p | p <;> exact (frame p).2.2.2.1

#print axioms split
#print axioms unique
#print axioms frame
#print axioms enter_path
#print axioms reads
end FormLang.Architecture.ServicePlatformRouteCuts
