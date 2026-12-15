import FormLang.Statistics.Finite

/-! Exact one-sided confidence statements. `true` marks a failure. The
product model is an assumption about sampling, not inferred from the log.
The error probability concerns issuing a false claim over repeated samples,
not a posterior probability given an observed clean run. -/
namespace FormLang.Statistics
namespace Confidence

/-- Extend every path by both independent Bernoulli outcomes. -/
private def step (p : Risk) (xs : Dist (List Bool)) : Dist (List Bool) :=
  xs.flatMap fun (w,s) => [((p.den - p.num)*w,false::s),(p.num*w,true::s)]

private theorem step_mass (p : Risk) (xs : Dist (List Bool)) (e : List Bool → Bool) :
    (step p xs).mass e = (p.den - p.num) * xs.mass (fun s => e (false::s)) +
      p.num * xs.mass (fun s => e (true::s)) := by
  induction xs with
  | nil => simp [step,Dist.mass]
  | cons a xs ih =>
    rcases a with ⟨w,s⟩
    change Dist.mass (((p.den-p.num)*w,false::s)::(p.num*w,true::s)::step p xs) e = _
    simp only [Dist.mass,List.map,List.foldr,Nat.mul_add] at ih ⊢
    cases h : e (false::s) <;> cases k : e (true::s) <;> simp [h,k] at * <;> omega

private def paths (p : Risk) : Nat → Dist (List Bool)
  | 0 => [(1,[])]
  | n+1 => step p (paths p n)

private theorem paths_total (p : Risk) (n : Nat) :
    (paths p n).mass (fun _ => true) = p.den ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [paths,step_mass,ih,← Nat.add_mul,Nat.sub_add_cancel p.bounded,
      Nat.pow_succ,Nat.mul_comm]

/-- Explicit finite product law for `n` iid trials of failure rate `p`. -/
def iid (p : Risk) (n : Nat) : Law (List Bool) where
  data := paths p n
  positive := by rw [paths_total]; exact Nat.pow_pos p.positive

/-- Check the first `n` outcomes, rejecting truncated samples. -/
def clean : Nat → List Bool → Bool
  | 0, _ => true
  | _+1, [] => false
  | n+1, b::s => !b && clean n s

theorem clean_mass (p : Risk) {n horizon : Nat} (h : n ≤ horizon) :
    (iid p horizon).data.mass (clean n) = (p.den-p.num)^n * p.den^(horizon-n) := by
  change (paths p horizon).mass _ = _
  induction n generalizing horizon with
  | zero => simp [clean,paths_total]
  | succ n ih =>
    cases horizon with
    | zero => omega
    | succ m =>
      rw [paths,step_mass]
      simp [clean,Dist.mass_false,ih (Nat.le_of_succ_le_succ h),Nat.pow_succ,
        Nat.mul_left_comm,Nat.mul_comm]

/-- Invert the zero-failure test at rational threshold `q` and error `α`.
A passing design issues the strict claim `p < q` only on a clean prefix. -/
def enough (q α : Risk) (n : Nat) : Bool :=
  decide (α.den * (q.den-q.num)^n ≤ α.num * q.den^n)

theorem clean_iff (p α : Risk) {n horizon : Nat} (h : n ≤ horizon) :
    (iid p horizon).AtMost (clean n) α ↔ enough p α n = true := by
  unfold Law.AtMost enough
  rw [clean_mass p h,decide_eq_true_eq]
  change _ * _ ≤ _ * (paths p horizon).mass (fun _ => true) ↔ _
  rw [paths_total,show p.den^horizon = p.den^n * p.den^(horizon-n) by
    rw [← Nat.pow_add,Nat.add_sub_of_le h],← Nat.mul_assoc,← Nat.mul_assoc]
  exact ⟨fun a => Nat.le_of_mul_le_mul_right a (Nat.pow_pos p.positive),
    fun a => Nat.mul_le_mul_right _ a⟩

private theorem enough_mono {p q α : Risk} {n : Nat} (ok : enough q α n)
    (bad : q.num*p.den ≤ p.num*q.den) : enough p α n := by
  simp only [enough,decide_eq_true_eq] at ok ⊢
  have rate : (p.den-p.num)*q.den ≤ (q.den-q.num)*p.den := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm p.den]; omega
  have pow := Nat.pow_le_pow_left rate n
  rw [Nat.mul_pow,Nat.mul_pow] at pow
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := n) q.positive)
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (p.den^n)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ pow) (by
    rw [← Nat.mul_assoc,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ok)

/-- A false declaration occurs only when the rate reaches or exceeds the
threshold and the observed prefix has zero failures. -/
def falseClaim (p q : Risk) (n : Nat) : List Bool → Bool :=
  if q.num*p.den ≤ p.num*q.den then clean n else fun _ => false

theorem coverage (p q α : Risk) {n horizon : Nat} (h : n ≤ horizon)
    (ok : enough q α n) : (iid p horizon).AtMost (falseClaim p q n) α := by
  by_cases bad : q.num*p.den ≤ p.num*q.den
  · simpa [falseClaim,bad] using (clean_iff p α h).mpr (enough_mono ok bad)
  · simp [Law.AtMost,falseClaim,bad,Dist.mass_false]

/-- Sharpness: at the boundary itself the checker is necessary as well. -/
theorem enough_iff (q α : Risk) (n : Nat) : enough q α n = true ↔
    ∀ p, (iid p n).AtMost (falseClaim p q n) α := by
  refine ⟨fun ok p => coverage p q α (Nat.le_refl _) ok,fun h => ?_⟩
  apply (clean_iff q α (Nat.le_refl n)).mp
  simpa [falseClaim] using h q

structure Look where
  n : Nat
  limit : Risk
  error : Risk

/-- A false strict upper bound issued at this look. -/
def miss (p : Risk) (l : Look) (k : List Bool) :=
  decide (l.limit.num * p.den ≤ p.num * l.limit.den) && clean l.n k

private theorem shorter {i j : Nat} (le : i ≤ j) (s : List Bool) : clean j s → clean i s := by
  induction i generalizing j s with
  | zero => simp [clean]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases s with
      | nil => simp [clean]
      | cons b s => simp [clean]; exact fun hb h => ⟨hb,ih (by omega : i ≤ j) s h⟩

/-- All looks share one pass streak. Hence even the union of false reports
is either empty or exactly the earliest offending clean-prefix event. -/
private theorem earliest (p : Risk) (ls : List Look) :
    (∀ k, ls.any (fun l => miss p l k) = false) ∨
    ∃ l ∈ ls, ∀ k, ls.any (fun j => miss p j k) = miss p l k ∧
      l.limit.num * p.den ≤ p.num * l.limit.den := by
  induction ls with
  | nil => exact .inl fun _ => rfl
  | cons l ls ih =>
    by_cases bad : l.limit.num * p.den ≤ p.num * l.limit.den
    · right
      rcases ih with emp | ⟨j,hj,eq⟩
      · exact ⟨l,by simp,fun k => ⟨by simp [emp k], bad⟩⟩
      have bj := (eq []).2
      by_cases le : l.n ≤ j.n
      · refine ⟨l,by simp,fun k => ⟨?_, bad⟩⟩
        rw [List.any_cons, (eq k).1]
        by_cases hk : clean l.n k
        · simp [miss, bad, hk]
        · have no := mt (shorter le k) hk
          simp [miss, hk, no]
      · refine ⟨j,by simp [hj],fun k => ⟨?_, bj⟩⟩
        rw [List.any_cons, (eq k).1]
        by_cases hk : clean j.n k
        · simp [miss, bj, hk]
        · have no := mt (shorter (by omega : j.n ≤ l.n) k) hk
          simp [miss, hk, no]
    · rcases ih with emp | ⟨j,hj,eq⟩
      · left; intro k; rw [List.any_cons, emp k]; simp [miss, bad]
      · right; refine ⟨j,by simp [hj],fun k => ⟨?_, (eq k).2⟩⟩
        rw [List.any_cons, (eq k).1]; simp [miss, bad]

/-- A stop rule may select any scheduled report, even retrospectively.
For these nested events each look can use the full budget. -/
theorem stopping (p budget : Risk) (h : Nat) (ls : List Look)
    (valid : ∀ l ∈ ls, l.n ≤ h ∧ enough l.limit l.error l.n)
    (cap : ∀ l ∈ ls, budget.den * l.error.num ≤ budget.num * l.error.den)
    (report : List Bool → Bool) (onlyMiss : ∀ k, report k → ls.any (fun l => miss p l k)) :
    (iid p h).AtMost report budget := by
  apply Law.weaken _ onlyMiss
  rcases earliest p ls with emp | ⟨l,hl,eq⟩
  · simp [Law.AtMost, funext emp, Dist.mass_false]
  have bad := (eq []).2
  have same : (fun k => ls.any (fun j => miss p j k)) = clean l.n := by
    funext k; rw [(eq k).1]; simp [miss, bad]
  rw [same]
  obtain ⟨within,ok⟩ := valid l hl
  have bound := (clean_iff p l.error within).mpr (enough_mono ok bad)
  unfold Law.AtMost at *
  apply Nat.le_of_mul_le_mul_left _ l.error.positive
  rw [Nat.mul_left_comm, Nat.mul_left_comm l.error.den budget.num]
  exact Nat.le_trans (Nat.mul_le_mul_left _ bound) (by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (cap l hl))

/-- A conventional finite spending schedule in common denominator units. -/
theorem spending (p budget : Risk) (h : Nat) (ls : List Look)
    (valid : ∀ l ∈ ls, l.n ≤ h ∧ enough l.limit l.error l.n)
    (units : ∀ l ∈ ls, l.error.den = budget.den)
    (spent : (ls.map fun l => l.error.num).sum ≤ budget.num) :
    (iid p h).AtMost (fun k => ls.any (fun l => miss p l k)) budget := by
  refine stopping p budget h ls valid ?_ _ (fun _ x => x)
  intro l hl
  rw [units l hl, Nat.mul_comm budget.den]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ spent
  clear valid units spent
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hl with rfl | tail
    · omega
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

private def fivePercent : Risk := ⟨5,100,by decide,by decide⟩

set_option exponentiation.threshold 300 in
/-- With 95% coverage, 299 clean trials certify a rate below one percent.
The same claim at 298 trials fails at the boundary. -/
theorem onePercent_cutoff : enough onePercent fivePercent 299 = true ∧
    enough onePercent fivePercent 298 = false := by decide

example : ¬(iid onePercent 298).AtMost (clean 298) fivePercent := by
  rw [clean_iff onePercent fivePercent (Nat.le_refl _),onePercent_cutoff.2]
  decide

example : clean 3 [false,true,false] = false ∧ clean 3 [false,false] = false := by decide

private def looks : List Look :=
  [⟨2,⟨1,2,by decide,by decide⟩,⟨2,8,by decide,by decide⟩⟩,
   ⟨6,⟨1,3,by decide,by decide⟩,⟨1,8,by decide,by decide⟩⟩]

example (p : Risk) : (iid p 6).AtMost (fun s => looks.any (fun l => miss p l s))
    ⟨3,8,by decide,by decide⟩ := by
  apply spending
  · simp only [looks,List.mem_cons,List.not_mem_nil,or_false]
    rintro l (rfl | rfl) <;> decide
  · simp only [looks,List.mem_cons,List.not_mem_nil,or_false]
    rintro l (rfl | rfl) <;> rfl
  · decide

end Confidence
end FormLang.Statistics
