import FormLang.Architecture.Synthesis
import FormLang.Statistics.Selection
import FormLang.Statistics.Quantile

/-! Profiles guide selection, never correctness. The measured resource is
that of the compiled action. Runtime choice and profiling overhead are not
charged by this model and must be accounted for separately at release. -/
namespace FormLang.Statistics.Profile
open Architecture Architecture.Synthesis Isa
variable {S A I : Type} {D : Spec S A} {view : MSt → S}
  (F : Family I D view) (pool : Choices I) (metric : Res)

def greedy (a : A) := (pool.minimize fun i => ⟨(F.price i a).get metric,1,by decide⟩).val

def problem : OnlineProblem where
  Trace := A
  Pol := I
  cost i a := (F.price i a).get metric
  opt a := (F.price (greedy F pool metric a) a).get metric

def choose (d : Law A) := selectExpected (problem F pool metric) pool d

/-- Safe even on an action absent from the training distribution. -/
def compileProfile (d : Law A) : Certified D view := F.build (choose F pool metric d).val

theorem optimized (d : Law A) (s : MSt) (a : A) (safe : D.safe (view s))
    (en : D.enabled (view s) a) :
    let i := (choose F pool metric d).val
    (∀ j ∈ pool, (problem F pool metric).expCost d.data i ≤
      (problem F pool metric).expCost d.data j) ∧
    ∃ t, Run (compileProfile F pool metric d).program s a t (F.price i a) ∧
      D.next (view s) a (view t) (F.price i a) ∧ D.safe (view t) := by
  exact ⟨fun j hj => (expectedLoss_le _ _ _ _).mp ((choose F pool metric d).property.2 j hj),
    F.compiled _ s a safe en⟩

/-- A percentile objective is admissible only for a generator which already
implements the deterministic spec. Selection must meet the threshold if any
member of this pool can meet it. -/
def Satisfies (d : Law A) (limit : Nat) (r : Risk) (i : I) :=
  Implements D view (F.build i).program ∧
    d.quantile (fun a => (F.price i a).get metric) r ≤ limit

theorem chooseTail (d : Law A) (limit : Nat) (r : Risk) {j : I} (hj : j ∈ pool)
    (feasible : Satisfies F metric d limit r j) :
    Satisfies F metric d limit r
      (selectTail pool (fun i a => (F.price i a).get metric) limit d).val := by
  refine ⟨(F.build _).checked, (Law.quantile_le_iff ..).mpr ?_⟩
  exact selectTail_feasible pool (fun i a => (F.price i a).get metric) limit d hj ((Law.quantile_le_iff ..).mp feasible.2)

/-- Select per action before emission, with an optional bounded deviation from
its best candidate (e.g. an adaptive policy using a stale prediction). -/
def adaptive (policy : A → I) : Certified D view where
  program a := (F.build (policy a)).program a
  checked s a := (F.build (policy a)).checked s a

def spent (policy : A → I) (actions : List A) :=
  (actions.map fun a => (F.price (policy a) a).get metric).sum

theorem regret (policy : A → I) (slack : A → Nat)
    (near : ∀ a, (F.price (policy a) a).get metric ≤ (problem F pool metric).opt a + slack a)
    (actions : List A) (competitor : A → I) (valid : ∀ a, competitor a ∈ pool) :
    spent F metric policy actions ≤ spent F metric competitor actions + (actions.map slack).sum := by
  induction actions with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    have best := (pool.minimize fun i => ⟨(F.price i a).get metric,1,by decide⟩).property.2 _ (valid a)
    have le : (problem F pool metric).opt a ≤ (F.price (competitor a) a).get metric := by
      change (problem F pool metric).opt a * 1 ≤ (F.price (competitor a) a).get metric * 1 at best
      simpa using best
    have := near a
    simp only [spent,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem greedy_optimal (actions : List A) (competitor : A → I) (valid : ∀ a, competitor a ∈ pool) :
    spent F metric (greedy F pool metric) actions ≤ spent F metric competitor actions := by
  have z : (actions.map fun _ => 0 : List Nat).sum = 0 := by
    induction actions with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have h := regret F pool metric (greedy F pool metric) (fun _ => 0)
    (fun _ => Nat.le_refl _) actions competitor valid
  rwa [z,Nat.add_zero] at h

end FormLang.Statistics.Profile
