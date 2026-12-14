import FormLang.Hardware.Xps388H

/-! Conditional cycle bounds for a fixed dynamic trace. No throughput fact
is inferred from CPU inventory. Each cut can count a different resource,
including a shared pool. Overlapping cuts are never added together. -/
namespace FormLang.Hardware.TraceCapacity

structure Cut where
  demand : Nat
  width : Nat
  positive : 0 < width := by decide

def Cut.floor (c : Cut) := (c.demand + c.width - 1) / c.width

theorem Cut.floor_le (c : Cut) (n : Nat) : c.floor ≤ n ↔ c.demand ≤ n * c.width := by
  rw [floor, Nat.div_le_iff_le_mul c.positive]
  have := c.positive
  omega

/-- Resource credits assigned to cycles. Different resources may be charged
at different pipeline stages. Uncounted work is free. -/
def Cut.Covered (c : Cut) (n : Nat) : Prop :=
  ∃ slots : List Nat, slots.length ≤ n ∧ c.demand ≤ slots.sum ∧
    ∀ x ∈ slots, x ≤ c.width

private theorem budget (xs : List Nat) (w : Nat) (h : ∀ x ∈ xs, x ≤ w) :
    xs.sum ≤ xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm x]
    exact Nat.add_le_add (ih fun y hy => h y (by simp [hy])) (h x (by simp))

/-- Optimal in the relaxation: unused slots are allowed and resource
schedules need not agree on instruction order or dependencies. -/
theorem Cut.iff_floor (c : Cut) (n : Nat) : c.Covered n ↔ c.floor ≤ n := by
  rw [floor_le]
  constructor
  · rintro ⟨xs, len, work, cap⟩
    exact Nat.le_trans work (Nat.le_trans (budget xs _ cap) (Nat.mul_le_mul_right _ len))
  · intro h
    exact ⟨List.replicate n c.width, by simp, by simpa using h, by simp⟩

def bound : List Cut → Nat
  | [] => 0
  | c :: cs => max c.floor (bound cs)

theorem exact_bound (cs : List Cut) (n : Nat) :
    bound cs ≤ n ↔ ∀ c ∈ cs, Cut.Covered c n := by
  induction cs with
  | nil => simp [bound]
  | cons c cs ih => simp only [bound, Nat.max_le, ih, List.forall_mem_cons, Cut.iff_floor]

theorem strengthen {cs ds : List Cut} (h : cs ⊆ ds) : bound cs ≤ bound ds :=
  (exact_bound _ _).mpr fun c hc => (exact_bound ds _).mp (Nat.le_refl _) c (h hc)

/-- The caller must supply the trace-to-world refinement, including caps
and the measurement window. Inventory alone permits zero cycles. -/
theorem world_floor (w : Xps388H.World) (cpu : Xps388H.Cpu) (code : List UInt8)
    (cs : List Cut) (covers : ∀ c ∈ cs, Cut.Covered c (w.cycles cpu code)) :
    bound cs ≤ w.cycles cpu code := (exact_bound _ _).mpr covers

end FormLang.Hardware.TraceCapacity
