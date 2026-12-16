import FormLang.Architecture.ServiceResidentRestartDefs

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

private theorem Rows.append {p es js fs ks} (l : Rows p es js) (r : Rows p fs ks) :
    Rows p (es ++ fs) (js ++ ks) where
  packets := by rw [List.map_append, List.map_append, l.packets, r.packets]
  results := by rw [List.map_append, List.map_append, l.results, r.results]
  balances := by rw [List.map_append, List.map_append, l.balances, r.balances]
  charges := by rw [List.map_append, List.map_append, l.charges, r.charges]
  spent := by rw [List.map_append, List.sum_append, l.spent, r.spent, List.length_append]

theorem Linked.empty (p : Nat) (a : Snapshot) : Linked p a [] a [] :=
  ⟨.nil a, [], List.nil_sublist _, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Linked.gap {p a r z} (s : Rate.Step p a r z) : Linked p a [r] z [] :=
  ⟨.cons s (.nil z), [], List.nil_sublist _, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Linked.append {p a xs b es ys c fs} (l : Linked p a xs b es)
    (r : Linked p b ys c fs) : Linked p a (xs ++ ys) c (es ++ fs) := by
  obtain ⟨left, js, sub, rows⟩ := l
  obtain ⟨right, ks, sub', rows'⟩ := r
  refine ⟨?_, js ++ ks, ?_, rows.append rows'⟩
  · clear sub rows
    induction left with
    | nil => exact right
    | cons step _ ih => exact .cons step (ih right)
  · rw [List.filterMap_append]
    exact sub.append sub'

#print axioms Linked.empty
#print axioms Linked.gap
#print axioms Linked.append

end FormLang.Architecture.ServiceResident.Grant.Restart
