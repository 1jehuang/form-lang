import FormLang.Core

/-!
# Systems level: heaps, footprints, and the frame rule

Memory is a heap `Addr → Val` (raw pointers, MMIO registers and page-table
entries are all addresses). An operation is *local* to a footprint `fp` (its
permission) if it leaves every address outside `fp` unchanged, and its effect on
`fp` and its cost depend only on the contents of `fp`. Locality composes, which
gives the frame rule: code proven against its own footprint keeps its result and
its exact cost whatever the rest of memory holds, and never touches it.
-/

namespace FormLang
variable {R : Type} {Addr Val : Type}

abbrev Heap (Addr Val : Type) := Addr → Val

def Local (fp : Addr → Prop) (f : Heap Addr Val → Heap Addr Val × Cost R) : Prop :=
  (∀ h a, ¬ fp a → (f h).1 a = h a) ∧
  (∀ h h', (∀ a, fp a → h a = h' a) → (∀ a, fp a → (f h).1 a = (f h').1 a) ∧ (f h).2 = (f h').2)

variable {fp : Addr → Prop}

theorem local_seq {f g : Heap Addr Val → Heap Addr Val × Cost R}
    (hf : Local fp f) (hg : Local fp g) : Local fp (seqC f g) := by
  refine ⟨fun h a ha => ?_, fun h h' heq => ?_⟩
  · show (g (f h).1).1 a = h a
    rw [hg.1 _ a ha, hf.1 h a ha]
  · obtain ⟨f1, f2⟩ := hf.2 h h' heq
    obtain ⟨g1, g2⟩ := hg.2 _ _ f1
    exact ⟨g1, by show (f h).2 + _ = (f h').2 + _; rw [f2, g2]⟩

theorem local_iter {f : Heap Addr Val → Heap Addr Val × Cost R} (hf : Local fp f) :
    ∀ n, Local fp (iterC f n)
  | 0 => ⟨fun _ _ _ => rfl, fun _ _ heq => ⟨heq, rfl⟩⟩
  | n + 1 => local_seq hf (local_iter hf n)

/-- Programs whose branches read only their own footprint. -/
def FpBranches (fp : Addr → Prop) : Prog Op (Heap Addr Val) → Prop
  | .op _ => True
  | .skip => True
  | .seq p q => FpBranches fp p ∧ FpBranches fp q
  | .ite c p q => (∀ h h', (∀ a, fp a → h a = h' a) → c h = c h') ∧ FpBranches fp p ∧ FpBranches fp q
  | .rep _ p => FpBranches fp p

/-- **Frame rule.** Local operations make local programs. -/
theorem exec_local {Op : Type} {step : Op → Heap Addr Val → Heap Addr Val × Cost R}
    (hop : ∀ o, Local fp (step o)) : ∀ P, FpBranches fp P → Local fp (exec step P) := by
  intro P
  induction P with
  | op o => intro _; exact hop o
  | skip => intro _; exact ⟨fun _ _ _ => rfl, fun _ _ heq => ⟨heq, rfl⟩⟩
  | seq p q hp hq => intro ⟨h1, h2⟩; exact local_seq (hp h1) (hq h2)
  | ite c p q hp hq =>
    intro ⟨hc, h1, h2⟩
    refine ⟨fun h a ha => ?_, fun h h' heq => ?_⟩
    · simp only [exec]; cases c h
      · exact (hq h2).1 h a ha
      · exact (hp h1).1 h a ha
    · simp only [exec]; rw [hc h h' heq]; cases c h'
      · exact (hq h2).2 h h' heq
      · exact (hp h1).2 h h' heq
  | rep n p hp => intro h; exact local_iter (hp h) n

/-- The frame rule in its usual form: run in a bigger heap, the frame is untouched
and the cost is exactly the cost proven in isolation. -/
theorem frame {Op : Type} {step : Op → Heap Addr Val → Heap Addr Val × Cost R}
    (hop : ∀ o, Local fp (step o)) {P : Prog Op (Heap Addr Val)} (hP : FpBranches fp P)
    (small big : Heap Addr Val) (hagree : ∀ a, fp a → small a = big a) :
    (∀ a, ¬ fp a → (exec step P big).1 a = big a) ∧
    (∀ a, fp a → (exec step P big).1 a = (exec step P small).1 a) ∧
    (exec step P big).2 = (exec step P small).2 := by
  have hl := exec_local hop P hP
  obtain ⟨e1, e2⟩ := hl.2 big small (fun a ha => (hagree a ha).symm)
  exact ⟨hl.1 big, e1, e2⟩

end FormLang
