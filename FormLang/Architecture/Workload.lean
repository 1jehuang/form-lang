import FormLang.Architecture.Synthesis

/-! Exact compiled costs and Pareto search for finite action sequences. -/
namespace FormLang.Architecture.Synthesis.Family
open Isa Sys

variable {S A I : Type} {D : Spec S A} {view : MSt → S}

/-- The next action must be enabled after every permitted outcome of its
predecessor. This condition is independent of the design being compared. -/
def EnabledWorkload (D : Spec S A) (s : S) : List A → Prop
  | [] => True
  | a :: as => D.enabled s a ∧ ∀ t c, D.next s a t c → EnabledWorkload D t as

variable (F : Family I D view)

def totalPrice (i : I) : List A → Cost Res
  | [] => 0
  | a :: as => F.price i a + totalPrice i as

/-- Generate each action independently so its register allocation agrees
with the certified program, then sequence the resulting statements. -/
def workloadCode (i : I) : List A → Stmt
  | [] => .asm []
  | a :: as => .seq (gen ((F.build i).program a)) (workloadCode i as)

theorem eval_workload (i : I) (s : MSt) (as : List A)
    (hs : D.safe (view s)) (ha : EnabledWorkload D (view s) as) :
    ∃ t, Eval (F.workloadCode i as) s t (F.totalPrice i as) ∧ D.safe (view t) := by
  induction as generalizing s with
  | nil => exact ⟨s, .asm .refl, hs⟩
  | cons a as ih =>
    obtain ⟨enabled, rest⟩ := ha
    obtain ⟨u, he⟩ := F.exactCost i s a hs enabled
    have run : Run (F.build i).program s a u (F.price i a) := sys_correct _ he
    obtain ⟨next, safe⟩ := (F.build i).checked.refines hs enabled run
    obtain ⟨t, tail, final⟩ := ih u safe (rest _ _ next)
    exact ⟨t, .seq he tail, final⟩

theorem compiled_workload (i : I) (s : MSt) (as : List A)
    (hs : D.safe (view s)) (ha : EnabledWorkload D (view s) as) :
    let code := compile (F.workloadCode i as)
    ∃ t, Steps code 0 s code.length t (F.totalPrice i as) ∧ D.safe (view t) := by
  obtain ⟨t, he, safe⟩ := F.eval_workload i s as hs ha
  exact ⟨t, compile_run he, safe⟩

/-- Compare total vectors, not the frontiers of individual actions. -/
def workloadFrontier (as : List A) (allow : I → Bool) (pool : List I) : List I :=
  let valid := pool.filter allow
  valid.filter fun i => valid.all fun j => !(beats (F.totalPrice j as) (F.totalPrice i as))

theorem mem_workloadFrontier_iff {as : List A} {allow : I → Bool} {pool : List I} {i : I} :
    i ∈ F.workloadFrontier as allow pool ↔ i ∈ pool ∧ allow i = true ∧
      ∀ j ∈ pool, allow j = true → ¬ Dominates (F.totalPrice j as) (F.totalPrice i as) := by
  simp only [workloadFrontier, List.mem_filter, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, beats_iff, and_assoc, and_imp]

end FormLang.Architecture.Synthesis.Family
