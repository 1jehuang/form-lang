import FormLang.Architecture.ServiceResidentScrubCheck
import FormLang.Architecture.ServiceResidentScrubFast
import FormLang.Architecture.ServiceResidentScrubReplay

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

/-- Share the reader selected by the recorded stores across the scan. -/
def frozen (m : Bytes) (ws : List Nat) : Reader :=
  let read := cached m ws
  fun _ => read

private theorem frozen_act (m : Bytes) (s : S) (op : Op) (len : Nat) :
    act (frozen m s.stores) op len s = act (live m) op len s := by
  cases op <;> first | rfl | simp only [act, rep, frozen, cached_live]

/-- Store histories grow by prepending, so equal endpoints rule out any
intervening store. Instruction fetch still uses the supplied source. -/
theorem fixed {code : Source} {m : Bytes} {s t : S} {n}
    (p : Path (live m) s t n) (valid : Intact code t.stores) (same : t.stores = s.stores) :
    run code (frozen m s.stores) n s = some t := by
  refine Path.execute ?_ valid
  clear valid
  induction p with
  | refl => exact .refl _
  | @step s u t op len k f a rest ih =>
    have one : Path (live m) s u 1 := .step f a (.refl _)
    obtain ⟨xs, hx⟩ := one.histories.1
    obtain ⟨ys, hy⟩ := rest.histories.1
    have empty : ys ++ xs = [] := by
      apply List.append_cancel_right (bs := s.stores)
      rw [List.append_assoc, ← hx, ← hy, same, List.nil_append]
    have eq : u.stores = s.stores := by
      rw [hx, (List.append_eq_nil_iff.mp empty).2, List.nil_append]
    refine .step f (by rw [frozen_act]; exact a) ?_
    rw [← eq]
    exact ih (same.trans eq.symm)

theorem read_cached {b} (h : check b) (r : Regs) (c : Bool) (m : Bytes) (code : Source)
    (ok : Intact code (writes b).reverse) :
    run code (frozen m (scanStart b r c).stores) 10267 (scanStart b r c) = some (final b r c) := by
  refine fixed (confirm h r c (matches_live h m)) ?_ rfl
  simpa only [final, result] using ok

#print axioms fixed
#print axioms read_cached
end FormLang.Architecture.ServiceResidentWipe.Scrub
