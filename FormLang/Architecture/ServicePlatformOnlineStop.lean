import FormLang.Architecture.ServicePlatformHandlerRun

/-! Stop at the first observed endpoint, preserving the unused part of the instruction budget. -/
namespace FormLang.Architecture.ServicePlatformOnlineStop
open BootSerialReturn (S)
open ServicePlatformHandlerRun (run)

def seek (step : S → Option S) (done : S → Bool) : Nat → S → Option (S × Nat)
  | 0,s => if done s then some (s,0) else none
  | n+1,s => if done s then some (s,n+1) else (step s).bind (seek step done n)

variable {step : S → Option S} {done : S → Bool} {s u : S} {n left fuel : Nat}

theorem sound (ok : seek step done fuel s = some (u,left)) :
    ∃ k, fuel = k + left ∧ run step k s = some u ∧ done u = true := by
  induction fuel generalizing s with
  | zero =>
    rw [seek] at ok
    split at ok
    · rename_i d; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨0,rfl,rfl,d⟩
    · contradiction
  | succ a ih =>
    rw [seek] at ok
    split at ok
    · rename_i d; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨0,(Nat.zero_add _).symm,rfl,d⟩
    · obtain ⟨t,h,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨k,eq,rest,d⟩ := ih more
      refine ⟨k+1,by omega,?_,d⟩
      rw [run,h]; exact rest

theorem hit (path : run step n s = some u) (last : done u = true)
    (prior : ∀ j, j < n → ∀ v, run step j s = some v → done v ≠ true) (rest : Nat) :
    seek step done (n + rest) s = some (u,rest) := by
  induction n generalizing s with
  | zero =>
    have eq : s = u := Option.some.inj path
    subst s
    cases rest <;> simp [seek,last]
  | succ a ih =>
    rw [run] at path
    obtain ⟨v,h,more⟩ := Option.bind_eq_some_iff.mp path
    have miss := prior 0 (by omega) s rfl
    rw [Nat.succ_add,seek,ite_eq_right miss,h,Option.bind_some]
    apply ih more
    intro j lt t p
    apply prior (j+1) (by omega) t
    rw [run,h]; exact p

#print axioms sound
#print axioms hit
end FormLang.Architecture.ServicePlatformOnlineStop
