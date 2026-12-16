import FormLang.Architecture.ServiceResidentGrantRate

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

theorem balance {i a xs z pre post} (tr : Rate.Trace i a xs z)
    (cut : xs.filterMap granted = pre ++ post) :
    (pre.map (fun j => price j.q)).sum + (post.map (fun j => price j.q)).sum +
      z.account.fuel ≤ a.account.fuel ∧
    a.account.epoch + pre.length + post.length ≤ z.account.epoch := by
  constructor
  · simpa only [cut, List.map_append, List.sum_append] using fuel tr
  · obtain ⟨_, epoch, count, _⟩ := tr.meter
    rw [← approvals, List.length_map, cut, List.length_append] at count
    rw [epoch, Nat.add_assoc]
    exact Nat.add_le_add_left count _

theorem late {i a xs z pre post j} (tr : Rate.Trace i a xs z)
    (cut : xs.filterMap granted = pre ++ j :: post) :
    j.after.epoch ≤ z.account.epoch ∧ z.account.fuel ≤ j.after.fuel := by
  have mem : j ∈ xs.filterMap granted := by rw [cut]; simp
  obtain ⟨x, hx, issued⟩ := List.mem_filterMap.mp mem
  obtain ⟨ys, zs, rfl⟩ := List.append_of_mem hx
  obtain ⟨_, _, rest⟩ := tr.cut
  cases rest with
  | cons step tail =>
    cases step with
    | reject | reopen => contradiction
    | paid job _ sent =>
      cases sent with
      | false => contradiction
      | true =>
        cases Option.some.inj issued
        constructor
        · rw [tail.meter.2.1]
          exact Nat.le_add_right _ _
        · exact Nat.le_trans (Nat.le_add_left _ _) (fuel tail)

end FormLang.Architecture.ServiceResident.Grant
