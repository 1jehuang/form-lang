import FormLang.Architecture.ServiceResidentGrantLane

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

/-- Every record witnesses a successful paid grant. -/
inductive AllPaid : List Rate.Record → Prop where
  | nil : AllPaid []
  | cons {j t xs} (rest : AllPaid xs) : AllPaid (.paid j t true :: xs)

theorem AllPaid.live {xs} (p : AllPaid xs) : Continuous xs := by
  induction p with
  | nil => exact True.intro
  | cons _ ih => exact ih

theorem AllPaid.no_loss {xs} (p : AllPaid xs) (j t) : Rate.Record.paid j t false ∉ xs := by
  induction p with
  | nil => exact List.not_mem_nil
  | cons _ ih => simp [ih]

theorem AllPaid.append {xs ys} (p : AllPaid xs) (q : AllPaid ys) : AllPaid (xs ++ ys) := by
  induction p with
  | nil => exact q
  | cons _ ih => exact .cons ih

/-- Exact agreement on submitted frames leaves no unsent grant suffix. -/
theorem paid_lane {h : Header} {bs : List Batch} {i : Nat} {a : Rate.Snapshot} {xs z}
    (start : a.account = bank h.accounts i) (p : Rate.Trace i a xs z) (q : AllPaid xs)
    (fs : (xs.filterMap granted).map Job.f =
      ((bs.flatMap Batch.submitted).filter fun f => i == f.owner)) : Lane h bs i a xs z :=
  ⟨start, p, q.live, [], fs.trans (List.append_nil _).symm⟩

#print axioms AllPaid.live
#print axioms AllPaid.no_loss
#print axioms AllPaid.append
#print axioms paid_lane
end FormLang.Architecture.ServiceResident.Grant
