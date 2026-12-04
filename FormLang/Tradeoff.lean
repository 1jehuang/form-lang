import FormLang.Pareto
import FormLang.Tactics
import FormLang.Diff
import FormLang.Lemmas

/-!
# Trade-offs across layers: expose the knob, or lose the claim

Machine `L`: one effect (store an item: the counter goes up by one) in two ways,
`incF` (time 1, memory 2) and `incL` (time 2, memory 1). Neither dominates.

* `Store` exposes the choice as a mode. It is **cost-complete**, so a program
  Pareto optimal at `Store` is Pareto optimal on the machine (`fastN_pareto_machine`).
* `StoreH` hides it and always uses `incF`. It is **not** cost-complete
  (`hidden_not_complete`). Worse, at its own layer the fast program looks fully
  *optimal* (`hidden_optimal_at_layer`), yet on the machine it is not
  (`hidden_not_optimal_on_machine`): a program using `incL` uses less memory.
  The gap to the machine's memory optimum is exactly `n` units: the price of
  hiding the knob, which the framework makes explicit rather than hiding.
-/

namespace FormLang.Tradeoff

inductive Res | time | mem deriving DecidableEq

def c (t m : Nat) : Cost Res := ⟨fun | .time => t | .mem => m⟩

inductive MOp | incF | incL
inductive Mode | fast | lean
inductive SOp | put (m : Mode)
inductive HOp | put

abbrev L : Iface Res where
  Op := MOp
  St := Nat
  step | .incF, s => (s + 1, c 1 2) | .incL, s => (s + 1, c 2 1)

abbrev Store : Iface Res where
  Op := SOp
  St := Nat
  step | .put .fast, s => (s + 1, c 1 2) | .put .lean, s => (s + 1, c 2 1)

abbrev StoreH : Iface Res where
  Op := HOp
  St := Nat
  step | .put, s => (s + 1, c 1 2)

/-! ## A generic invariant: a cost measure proportional to progress -/

section Delta
variable {Op : Type} (step : Op → Nat → Nat × Cost Res) (g : Cost Res → Nat) (k : Nat)

def Prop1 (f : Nat → Nat × Cost Res) : Prop := ∀ s, s ≤ (f s).1 ∧ g (f s).2 = k * ((f s).1 - s)

theorem delta_measure (hg : Additive g) (hop : ∀ o, Prop1 g k (step o)) :
    ∀ P, Prop1 g k (exec step P) := by
  have hseq : ∀ {f h : Nat → Nat × Cost Res}, Prop1 g k f → Prop1 g k h → Prop1 g k (seqC f h) := by
    intro f h hf hh s
    obtain ⟨a1, a2⟩ := hf s
    obtain ⟨b1, b2⟩ := hh (f s).1
    refine ⟨Nat.le_trans a1 b1, ?_⟩
    simp only [seqC]; rw [hg.2, a2, b2, ← Nat.mul_add]; congr 1; omega
  have hiter : ∀ {f : Nat → Nat × Cost Res}, Prop1 g k f → ∀ n, Prop1 g k (iterC f n) := by
    intro f hf n
    induction n with
    | zero => intro s; exact ⟨Nat.le_refl _, by simp [iterC, hg.1]⟩
    | succ n ih => exact hseq hf ih
  intro P
  induction P with
  | op o => exact hop o
  | skip => intro s; exact ⟨Nat.le_refl _, by simp [exec, hg.1]⟩
  | seq p q hp hq => exact hseq hp hq
  | ite cnd p q hp hq => intro s; simp only [exec]; cases cnd s; exact hq s; exact hp s
  | rep n p hp => exact hiter hp n
end Delta

def sumTM : Cost Res → Nat := fun x => x.get .time + x.get .mem

theorem sumTM_add : Additive sumTM := additive_add (additive_get _) (additive_get _)

/-- On `Store`, every program's time + memory is exactly 3 per item stored. -/
theorem store_sum (P : Prog SOp Nat) : Prop1 sumTM 3 (exec Store.step P) :=
  delta_measure Store.step sumTM 3 sumTM_add
    (fun | .put .fast => fun s => ⟨by simp, by simp [sumTM, c]⟩
         | .put .lean => fun s => ⟨by simp, by simp [sumTM, c]⟩) P

/-- On `StoreH`, every program uses exactly 2 memory per item. -/
theorem hidden_mem (P : Prog HOp Nat) : Prop1 (fun x => x.get .mem) 2 (exec StoreH.step P) :=
  delta_measure StoreH.step _ 2 (additive_get _)
    (fun | .put => fun s => ⟨by simp, by simp [c]⟩) P

/-! ## Exposing the knob: cost-complete, Pareto transfers -/

def storeImpl : Impl Store L where
  abs s := s
  code | .put .fast => .op .incF | .put .lean => .op .incL
  exact o t := by cases o with | put m => cases m <;> exact ⟨rfl, rfl⟩

theorem store_complete : storeImpl.Complete :=
  storeImpl.complete_of_ops (fun s => s) (fun _ => rfl) (fun _ => rfl)
    (fun | .incF => .op (.put .fast) | .incL => .op (.put .lean))
    (fun o t => by cases o <;> exact ⟨rfl, Cost.le_refl _⟩)

def spec (n : Nat) : Nat → Nat → Prop := fun s s' => s' = s + n

def fastN (n : Nat) : Prog SOp Nat := .rep n (.op (.put .fast))
def leanN (n : Nat) : Prog SOp Nat := .rep n (.op (.put .lean))

theorem rep_post {Op : Type} {step : Op → Nat → Nat × Cost Res} {o : Op}
    (h : ∀ s, (step o s).1 = s + 1) : ∀ n s, (exec step (.rep n (.op o)) s).1 = s + n
  | 0, s => rfl
  | n + 1, s => by
    show (exec step (.rep n (.op o)) (step o s).1).1 = s + (n + 1)
    rw [rep_post h n, h]; omega

theorem fastN_cost (n s : Nat) : cost Store (fastN n) s = nsmul n (c 1 2) :=
  cost_rep_closed (I := Store) (p := .op (.put .fast)) (fun _ => rfl) n s

theorem leanN_cost (n s : Nat) : cost Store (leanN n) s = nsmul n (c 2 1) :=
  cost_rep_closed (I := Store) (p := .op (.put .lean)) (fun _ => rfl) n s

/-- Any correct `Store` program costs time + memory = 3n, so a cost vector with
time + memory = 3n cannot be dominated. -/
theorem pareto_of_sum {P : Prog SOp Nat} (n : Nat) (hP : Meets Store (spec n) P)
    (hsum : ∀ s, sumTM (cost Store P s) = 3 * n) : Pareto Store (spec n) P := by
  refine ⟨hP, fun Q hQ s ⟨hle, r, hr⟩ => ?_⟩
  have hq := (store_sum Q s).2
  have hpost : (exec Store.step Q s).1 = s + n := hQ s
  rw [hpost] at hq
  have hp := hsum s
  have h1 := hle .time; have h2 := hle .mem
  simp only [sumTM, cost] at hq hp h1 h2 hr
  cases r <;> omega

/-- Both ends of the trade-off curve are Pareto optimal at `Store`. -/
theorem fastN_pareto (n : Nat) : Pareto Store (spec n) (fastN n) :=
  pareto_of_sum n (fun s => rep_post (step := Store.step) (fun _ => rfl) n s)
    (fun s => by rw [fastN_cost]; simp [sumTM, nsmul, c]; omega)

theorem leanN_pareto (n : Nat) : Pareto Store (spec n) (leanN n) :=
  pareto_of_sum n (fun s => rep_post (step := Store.step) (fun _ => rfl) n s)
    (fun s => by rw [leanN_cost]; simp [sumTM, nsmul, c]; omega)

/-- **Pareto at the top ⇒ Pareto on the machine**, because the layer exposes the knob. -/
theorem fastN_pareto_machine (n : Nat) :
    Pareto L (storeImpl.pull (spec n)) (storeImpl.compile (fastN n)) :=
  storeImpl.pareto_transfer store_complete (fastN_pareto n)

theorem leanN_pareto_machine (n : Nat) :
    Pareto L (storeImpl.pull (spec n)) (storeImpl.compile (leanN n)) :=
  storeImpl.pareto_transfer store_complete (leanN_pareto n)

/-! ## Hiding the knob: not cost-complete, and "optimal" stops meaning anything -/

def hiddenImpl : Impl StoreH L where
  abs s := s
  code | .put => .op .incF
  exact o t := by cases o; exact ⟨rfl, rfl⟩

/-- The hidden layer is **not** cost-complete: nothing through it matches `incL`'s memory. -/
theorem hidden_not_complete : ¬ hiddenImpl.Complete := by
  intro ⟨_, h⟩
  obtain ⟨Q', hQ'⟩ := h (.op .incL)
  obtain ⟨hpost, hcost⟩ := hQ' (0 : Nat)
  have hp : (exec StoreH.step Q' 0).1 = 1 := hpost.symm
  have h1 : (exec StoreH.step Q' 0).2.get .mem ≤ 1 := hcost .mem
  have hm := (hidden_mem Q' 0).2
  rw [hp] at hm
  have hm' : (exec StoreH.step Q' 0).2.get .mem = 2 := hm
  omega

def fastH (n : Nat) : Prog HOp Nat := .rep n (.op .put)

/-- At its own layer, the hidden program is fully *optimal*: every correct
`StoreH` program costs exactly the same. -/
theorem hidden_optimal_at_layer (n : Nat) : Optimal StoreH (spec n) (fastH n) := by
  have hpost : ∀ s, post StoreH (fastH n) s = s + n := rep_post (step := StoreH.step) (fun _ => rfl) n
  refine ⟨hpost, fun Q hQ s r => ?_⟩
  have hc : cost StoreH (fastH n) s = nsmul n (c 1 2) := cost_rep_closed (fun _ => rfl) n s
  rw [hc]
  have hm := (hidden_mem Q s).2
  have hq : (exec StoreH.step Q s).1 = s + n := hQ s
  rw [hq] at hm
  -- time: each put costs one time unit, so time = n too
  have ht := (delta_measure StoreH.step (fun x => x.get .time) 1 (additive_get _)
    (fun | .put => fun s => ⟨by simp, by simp [c]⟩) Q s).2
  rw [hq] at ht
  simp only [cost, nsmul, c] at *
  cases r <;> simp only <;> omega

/-- ... yet on the machine it is **not** optimal: `incL` uses less memory. The
optimality claim did not transfer, because the layer is not cost-complete. -/
theorem hidden_not_optimal_on_machine (n : Nat) (hn : 0 < n) :
    ¬ Optimal L (hiddenImpl.pull (spec n)) (hiddenImpl.compile (fastH n)) := by
  intro ⟨_, h⟩
  have hl := h (.rep n (.op .incL)) (fun t => rep_post (step := L.step) (fun _ => rfl) n t) (0 : Nat) .mem
  have e1 : cost L (hiddenImpl.compile (fastH n)) (0 : Nat) = nsmul n (c 1 2) :=
    cost_rep_closed (I := L) (p := .op .incF) (fun _ => rfl) n 0
  have e2 : cost L (.rep n (.op MOp.incL)) (0 : Nat) = nsmul n (c 2 1) :=
    cost_rep_closed (I := L) (p := .op .incL) (fun _ => rfl) n 0
  rw [e1, e2] at hl
  simp [nsmul, c] at hl; omega

/-- What the hidden layer *can* honestly claim: optimal within the design class
"programs built on `StoreH`", with the price of hiding stated as a memory gap of
exactly `n` against the machine's best. -/
theorem price_of_hiding (n : Nat) :
    (cost L (hiddenImpl.compile (fastH n)) (0 : Nat)).get .mem =
      (cost L (.rep n (.op MOp.incL)) (0 : Nat)).get .mem + n := by
  show (cost L (.rep n (.op MOp.incF)) (0 : Nat)).get .mem = _
  rw [cost_rep_closed (I := L) (p := .op .incF) (fun _ => rfl) n 0,
    cost_rep_closed (I := L) (p := .op .incL) (fun _ => rfl) n 0]
  simp [nsmul]; omega

end FormLang.Tradeoff
