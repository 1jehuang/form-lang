/-!
# Resource vectors

A cost is a vector of natural-number counts indexed by a resource type `R`
(cycles, copies, allocations, syscalls, TLB flushes, bytes, ...). Costs add
pointwise and are ordered pointwise. Nothing here is specific to time.
-/

namespace FormLang

@[ext] structure Cost (R : Type) where
  get : R → Nat

namespace Cost
variable {R : Type}

instance : OfNat (Cost R) 0 := ⟨⟨fun _ => 0⟩⟩
instance : Add (Cost R) := ⟨fun a b => ⟨fun r => a.get r + b.get r⟩⟩
instance : LE (Cost R) := ⟨fun a b => ∀ r, a.get r ≤ b.get r⟩

@[simp] theorem zero_get (r : R) : (0 : Cost R).get r = 0 := rfl
@[simp] theorem add_get (a b : Cost R) (r : R) : (a + b).get r = a.get r + b.get r := rfl

theorem le_refl (a : Cost R) : a ≤ a := fun _ => Nat.le_refl _
theorem le_trans {a b c : Cost R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  fun r => Nat.le_trans (h1 r) (h2 r)
theorem le_antisymm {a b : Cost R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Cost.ext (funext fun r => Nat.le_antisymm (h1 r) (h2 r))
theorem add_le_add {a b c d : Cost R} (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d :=
  fun r => Nat.add_le_add (h1 r) (h2 r)
theorem zero_add (a : Cost R) : 0 + a = a := Cost.ext (funext fun _ => Nat.zero_add _)
theorem add_zero (a : Cost R) : a + 0 = a := Cost.ext (funext fun _ => Nat.add_zero _)
theorem add_assoc (a b c : Cost R) : a + b + c = a + (b + c) :=
  Cost.ext (funext fun _ => Nat.add_assoc _ _ _)

end Cost
end FormLang
