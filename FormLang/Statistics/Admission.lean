import FormLang.Runtime
import FormLang.Statistics.Quantile
import FormLang.Statistics.Evidence

/-! Additive proof obligations for statistical claims. These do not change
`Runtime.Released`, approve a policy, or authenticate device readings. -/
namespace FormLang.Statistics
open FormLang.Runtime

/-- Identity and validity interval pinned by the reviewer, not discovered by
sampling. Time and the live readings are supplied by the environment. -/
structure Context where
  artifact : Artifact
  platform : String
  workload : String
  protocol : String
  deriving DecidableEq

structure Window where
  target : Context
  first : Nat
  expires : Nat
  ordered : first < expires

def Window.current (w : Window) (live : Context) (now : Nat) : Bool :=
  decide (live = w.target ∧ w.first ≤ now ∧ now < w.expires)

/-- A monitor only inspects declared, observable preconditions. A rejected
reading withholds the claim. It never disables safety checks. -/
def monitor (w : Window) (live : Context) (now : Nat) (checks : List Bool) : Bool :=
  w.current live now && checks.all id

theorem monitor_iff (w : Window) (live : Context) (now : Nat) (checks : List Bool) :
    monitor w live now checks ↔ (live = w.target ∧ w.first ≤ now ∧ now < w.expires) ∧
      ∀ v ∈ checks, v = true := by simp [monitor,Window.current,List.all_eq_true]

theorem stale (w : Window) (live : Context) (now : Nat) (checks : List Bool)
    (bad : live ≠ w.target ∨ now < w.first ∨ w.expires ≤ now ∨ false ∈ checks) :
    monitor w live now checks = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨⟨eq,lo,hi⟩,all⟩ := (monitor_iff ..).mp ok
  rcases bad with h|h|h|h
  · exact h eq
  · exact Nat.not_lt_of_ge lo h
  · exact Nat.not_lt_of_ge h hi
  · exact Bool.false_ne_true (all _ h)

/-- A distribution is supplied separately for every permitted hardware world.
The threshold concerns the whole artifact metric, not the body alone. -/
structure Objective (c : ReleaseContract) where
  cases : (w : c.World) → Law (c.profile w).Case
  metric : c.Metric
  limit : Nat
  risk : Risk

def Objective.Meets {c : ReleaseContract} (p : Objective c) (a : Artifact) : Prop :=
  ∀ w, c.allowed w → (p.cases w).Tail (fun i => c.cost w i a p.metric) p.limit p.risk

/-- Reviewer fixes both the policy and its scope. A supplied report cannot
stand in for a theorem: evidence, its premises and the link are all required. -/
structure Qualified {c : ReleaseContract} (p : Objective c) (w : Window) (live : Context)
    (now : Nat) (checks : List Bool) {scope : Prop} (e : Evidence scope) : Prop where
  release : Released c live.artifact
  fresh : monitor w live now checks
  disclosed : e.ledger.Holds
  applicable : scope
  link : e.conclusion → p.Meets live.artifact

theorem Qualified.guarantee {c : ReleaseContract} {p : Objective c} {w live now checks}
    {scope : Prop} {e : Evidence scope} (q : Qualified p w live now checks e) :
    Released c w.target.artifact ∧ p.Meets w.target.artifact := by
  rw [← ((monitor_iff ..).mp q.fresh).1.1]
  exact ⟨q.release,q.link (e.sound q.disclosed q.applicable)⟩

/-- Per-input modeled runtime optimality implies tail optimality on the same
population, even against functional competitors. No measurements are needed. -/
theorem runtime_quantile {c : ReleaseContract} {a b : Artifact} (h : Released c a)
    (minimize : c.runtimeMinimum) (w : c.World) (hw : c.allowed w) (hb : c.Functional w b)
    (d : Law (c.profile w).Case) (r : Risk) :
    d.quantile (fun i => (c.profile w).cycles i a) r ≤
      d.quantile (fun i => (c.profile w).cycles i b) r := by
  rw [Law.quantile_le_iff]
  apply Law.transfer ((Law.quantile_le_iff d (fun i => (c.profile w).cycles i b) r _).mp (Nat.le_refl _))
  intro i hi
  exact Nat.le_trans (h.runtimeFunctional minimize hw i hb) hi

end FormLang.Statistics
