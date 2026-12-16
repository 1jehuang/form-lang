import FormLang.Architecture.ServiceResidentScrubHistory
import FormLang.Architecture.ServiceResidentScrubErase

/-! Incremental effects of the sequential resident projection only. -/
namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe ServiceResidentWipe.Scrub

def delta (op : Op) (s : S) : List Nat :=
  match op with
  | .store a => [a]
  | .stos => if s.r 1 = 0 then [] else [s.r 7]
  | _ => []

theorem delta_stores {rd op len s t} (h : act rd op len s = some t) :
    t.stores = delta op s ++ s.stores := by
  unfold act at h
  split at h
  · cases h
  cases op <;> try cases h <;> rfl
  case stos =>
    change rep rd false len s = some t at h
    unfold rep at h
    split at h
    · cases h
      simp [delta, *]
    unfold guard at h
    split at h <;> cases h
    simp [delta, *]
  case scas =>
    change rep rd true len s = some t at h
    unfold rep at h
    split at h
    · cases h
      rfl
    unfold guard at h
    split at h
    · cases hv : rd s.stores (s.r 7) <;> simp [hv] at h
      subst t
      rfl
    · cases h

theorem apply_delta {rd op len s t} (h : act rd op len s = some t) (m : BootByteWalk.Bytes) :
    erase (delta op s) (ram m s.stores) = ram m t.stores := by
  rw [delta_stores h, ram, ram, List.reverse_append, erase_append]
  cases op <;> simp [delta]
  split <;> rfl

theorem transfer {rd rd' : Reader} {op len s t} (h : act rd op len s = some t)
    (agree : ∀ a ∈ t.probes, rd' s.stores a = rd s.stores a) : act rd' op len s = some t := by
  unfold act at h ⊢
  split at h
  · cases h
  rename_i off
  rw [ite_eq_right off]
  cases op <;> try exact h
  case scas =>
    change rep rd true len s = some t at h
    change rep rd' true len s = some t
    unfold rep guard at h ⊢
    split at h
    · rw [ite_eq_left (by assumption)]
      exact h
    rename_i nz
    rw [ite_eq_right nz]
    split at h
    · rename_i ok
      rw [ite_eq_left ok]
      cases hv : rd s.stores (s.r 7) <;> simp [hv] at h
      subst t
      simp [agree (s.r 7) (by simp), hv]
    · cases h

#print axioms delta_stores
#print axioms apply_delta
#print axioms transfer
end FormLang.Architecture.ServiceResidentBus
