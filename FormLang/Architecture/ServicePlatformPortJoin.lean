import FormLang.Architecture.ServicePlatformPortOrder

namespace FormLang.Architecture.ServicePlatformPortJoin
open BootSerialReturn ServicePlatformPortOrder

theorem append {lsr n j a b} (x : Ordered lsr n a)
    (y : Ordered (fun i => lsr (n+i)) j b) : Ordered lsr (n+j) (a++b) := by
  induction y with
  | empty => simpa using x
  | @next m t v es _ first small ih =>
    obtain ⟨k, eq, hit, busy⟩ := first
    rw [← List.append_assoc, show t-m = (n+t)-(n+m) by omega]
    refine .next ih ⟨k, by omega, ?_, ?_⟩ small
    · simpa only [Nat.add_assoc] using hit
    · simpa only [Nat.add_assoc] using busy

theorem transfer {lsr other n es} (p : Ordered lsr n es)
    (h : ∀ i, i < n → (thre (other i) ↔ thre (lsr i))) : Ordered other n es := by
  induction p with
  | empty => exact .empty
  | next _ first small ih =>
    obtain ⟨k, eq, hit, busy⟩ := first
    refine .next (ih fun i hi => h i (by omega)) ⟨k, eq, ?_, ?_⟩ small
    · exact (h _ (by omega)).mpr hit
    · intro i hi ready
      exact busy i hi ((h _ (by omega)).mp ready)

#print axioms append
#print axioms transfer
end FormLang.Architecture.ServicePlatformPortJoin
