import FormLang.Architecture.ServicePlatformPortOrder

namespace FormLang.Architecture.ServicePlatformPortUnique
open BootSerialReturn ServicePortLog ServicePlatformPortOrder

private theorem first_unique {lsr n i j} (x : First lsr n i) (y : First lsr n j) : i = j := by
  obtain ⟨k, rfl, hit, before⟩ := x
  obtain ⟨l, rfl, hit', before'⟩ := y
  rcases Nat.lt_trichotomy k l with h | rfl | h
  · exact (before' k h hit).elim
  · rfl
  · exact (before l h hit').elim

private theorem writes_group (es : List Event) (k v : Nat) :
    writes (es ++ group k v) = writes es ++ [UInt8.ofNat v] := by
  simp [writes, group, List.filterMap_append]

/-- For a fixed status stream, transmitted bytes determine the read cursor and entire log. -/
theorem unique {lsr n j a b} (x : Ordered lsr n a) (y : Ordered lsr j b)
    (w : writes a = writes b) : n = j ∧ a = b := by
  induction x generalizing j b with
  | empty =>
    cases y with
    | empty => exact ⟨rfl, rfl⟩
    | next => rw [writes_group] at w; simp [writes] at w
  | @next n i v es _ first small ih =>
    rw [writes_group] at w
    cases y with
    | empty => simp [writes] at w
    | @next m j u fs prior first' small' =>
      rw [writes_group] at w
      obtain ⟨prefixEq, lastEq⟩ := List.append_inj' w rfl
      obtain ⟨rfl, rfl⟩ := ih prior prefixEq
      obtain rfl := first_unique first first'
      have byteEq := congrArg UInt8.toNat (List.cons.inj lastEq).1
      change v % 256 = u % 256 at byteEq
      rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small'] at byteEq
      subst u
      exact ⟨rfl, rfl⟩

#print axioms unique
end FormLang.Architecture.ServicePlatformPortUnique
