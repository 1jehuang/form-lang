import FormLang.Stage2.ProofBudgetExact

/-!
# Remeasuring through the first unaudited guest

Clean returns *strictly before* an index suffice. Do not assume any status
at the index itself or reuse subsequent slots of a failed audit: a new
parser return can change whether the checker is called at all.
-/
namespace FormLang.Stage2.ProofDriver.Budget
open Artifact (Bytes)
open ProofJobs (Job Module)
variable {bs : Bytes} {fuel more i cmd : Nat} {h g : RAM} {p : Module}

private def walkSlots (bs : Bytes) (fuel : Nat) (h : RAM) (total : Nat) (jobs : List Job) :=
  let io := ports bs fuel
  (process (attempt h io) total jobs).seen.flatMap fun j =>
    (parser j.kind,parserInput h j) ::
      if precheck h io j = 0 then [(parser j.kind+1,restore h (frame h io j))] else []

private theorem walk_cons (bs : Bytes) (fuel : Nat) (h : RAM) (total : Nat) (j : Job) (js : List Job) :
    walkSlots bs fuel h total (j :: js) =
      (parser j.kind,parserInput h j) ::
      (if precheck h (ports bs fuel) j = 0 then
        (parser j.kind+1,restore h (frame h (ports bs fuel) j)) ::
          (if attempt h (ports bs fuel) j = none then walkSlots bs fuel h (total+j.names.length) js else [])
       else []) := by
  simp only [walkSlots,process]
  split <;> rename_i eq
  · simp [eq]
  have pass := attempt_iff.mp eq
  simp [eq,pass.1,Result.cons]

/-- Every earlier occurrence is certified. This does not require clearance
of the slot at index i. -/
def Before (bs : Bytes) (fuel i : Nat) (xs : List (Nat × RAM)) : Prop :=
  ∀ k < i, ∃ c m, xs[k]? = some (c,m) ∧ clear bs fuel c m = true

private theorem Before.cons {xs : List (Nat × RAM)}
    (a : Before bs fuel (i+1) ((cmd,g) :: xs)) :
    clear bs fuel cmd g = true ∧ Before bs fuel i xs := by
  obtain ⟨_,_,hit,ok⟩ := a 0 (Nat.succ_pos _)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
  exact ⟨ok,fun k lt => a (k+1) (Nat.succ_lt_succ lt)⟩

private theorem parser_stable (ok : LinuxSeed.verify bs = true) (le : fuel ≤ more) (j : Job)
    (good : clear bs fuel (parser j.kind) (parserInput h j) = true) :
    precheck h (ports bs more) j = precheck h (ports bs fuel) j ∧
    frame h (ports bs more) j = frame h (ports bs fuel) j := by
  obtain ⟨_,old,_⟩ := clear_iff.mp good
  have ret := (invoke_iff ok).mp old
  have next := (invoke_iff ok).mpr (show Return bs more _ _ _ from
    {ret with count := Nat.le_trans ret.count le})
  have same : parsed h (ports bs more) j = parsed h (ports bs fuel) j := by
    rw [parsed,parsed,ports,ports,next,old]
  have eq : frame h (ports bs more) j = frame h (ports bs fuel) j := by rw [frame,frame,same]
  exact ⟨by simp only [precheck,same,eq],eq⟩

private theorem cons_at {cmd : Nat} {m : RAM} {q : Prop} [Decidable q]
    {r s : Option Fault} {xs ys : List (Nat × RAM)}
    (early : Before bs fuel i (if q then (cmd,m) :: (if r = none then xs else []) else []))
    (same : q → clear bs fuel cmd m = true → s = r)
    (later : ∀ k, Before bs fuel k xs → ys[k]? = xs[k]?) :
    (if q then (cmd,m) :: (if s = none then ys else []) else [])[i]? =
    (if q then (cmd,m) :: (if r = none then xs else []) else [])[i]? := by
  by_cases pass : q
  · rw [ite_eq_left pass] at early
    rw [ite_eq_left pass,ite_eq_left pass]
    cases i with
    | zero => rfl
    | succ k =>
      obtain ⟨test,prior⟩ := early.cons
      rw [same pass test,List.getElem?_cons_succ,List.getElem?_cons_succ]
      split <;> rename_i cond
      · rw [ite_eq_left cond] at prior
        exact later k prior
      rfl
  rw [ite_eq_right pass,ite_eq_right pass]

private theorem after_parse (ok : LinuxSeed.verify bs = true) (le : fuel ≤ more) (j : Job)
    (xs ys : List (Nat × RAM))
    (parse : clear bs fuel (parser j.kind) (parserInput h j) = true)
    (early : Before bs fuel i (if precheck h (ports bs fuel) j = 0 then
        (parser j.kind+1,restore h (frame h (ports bs fuel) j)) ::
          (if attempt h (ports bs fuel) j = none then xs else []) else []))
    (later : ∀ k, Before bs fuel k xs → ys[k]? = xs[k]?) :
    (if precheck h (ports bs more) j = 0 then
        (parser j.kind+1,restore h (frame h (ports bs more) j)) ::
          (if attempt h (ports bs more) j = none then ys else []) else [])[i]? =
    (if precheck h (ports bs fuel) j = 0 then
        (parser j.kind+1,restore h (frame h (ports bs fuel) j)) ::
          (if attempt h (ports bs fuel) j = none then xs else []) else [])[i]? := by
  obtain ⟨pre,fr⟩ := parser_stable ok le j parse
  rw [pre,fr]
  exact cons_at early (fun _ check =>
    (Tested.increase (show Tested bs fuel h j from ⟨parse,fun _ => check⟩) ok le).1) later

private theorem pair_at {xs ys : List (Nat × RAM)}
    (early : Before bs fuel i ((cmd,g) :: xs))
    (later : ∀ k, clear bs fuel cmd g = true → Before bs fuel k xs → ys[k]? = xs[k]?) :
    ((cmd,g) :: ys)[i]? = ((cmd,g) :: xs)[i]? := by
  cases i with
  | zero => rfl
  | succ k => exact later k early.cons.1 early.cons.2

private theorem walk_at (ok : LinuxSeed.verify bs = true) (le : fuel ≤ more) (total : Nat)
    (jobs : List Job) (early : Before bs fuel i (walkSlots bs fuel h total jobs)) :
    (walkSlots bs more h total jobs)[i]? = (walkSlots bs fuel h total jobs)[i]? := by
  induction jobs generalizing total i with
  | nil => simp [walkSlots,process]
  | cons j js ih =>
    rw [walk_cons] at early
    rw [walk_cons,walk_cons]
    exact pair_at early (fun _ parse prior => after_parse ok le j _ _ parse prior (fun _ => ih _))

theorem reached_at (ok : LinuxSeed.verify bs = true) (input : Input h p) (le : fuel ≤ more)
    (early : Before bs fuel i (reachedSlots bs fuel h)) :
    (reachedSlots bs more h)[i]? = (reachedSlots bs fuel h)[i]? := by
  simp only [reachedSlots,input.agree] at early ⊢
  exact walk_at ok le 0 p.jobs early

end FormLang.Stage2.ProofDriver.Budget
