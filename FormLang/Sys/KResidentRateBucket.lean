import Std

/-!
# Integer rate accounting for a resident account

Model the bucket branch of `scripts/serverless/ingress.py::_reserve`. Times
are signed `time_ns` samples, not measured elapsed times. Credit is stored in
nanoseconds, including fractions of a token. `none` as input means the row
has never been created. `none` as output means refusal, **not** a write.
The caller checks the account and decides whether the proposed row becomes
durable. A refused or abandoned attempt does not advance the high-water mark.
-/
namespace FormLang.Sys.KResident.Rate

def burst : Nat := 8
def period : Nat := 1_000_000_000
def capacity : Nat := burst * period

structure Row where
  updated : Int
  credit : Nat
  deriving DecidableEq, Repr

abbrev Bucket := Option Row

def refill (b : Bucket) (now : Int) : Row :=
  let old := b.getD ⟨now, capacity⟩
  ⟨max now old.updated, min capacity (old.credit + (now - old.updated).toNat)⟩

def charge? (b : Bucket) (now : Int) : Option Row :=
  let full := refill b now
  if full.credit < period then none else some ⟨full.updated, full.credit - period⟩

theorem refused_iff {b now} : charge? b now = none ↔ (refill b now).credit < period := by
  simp only [charge?]; split <;> simp_all

theorem charged_iff {b now r} : charge? b now = some r ↔
    r.updated = (refill b now).updated ∧ r.credit + period = (refill b now).credit := by
  cases r
  simp only [charge?]
  split
  · exact ⟨fun h => by contradiction, fun h => by omega⟩
  · simp only [Option.some.injEq, Row.mk.injEq]; omega

/-- Neither retrograde samples nor returning to the last recorded sample
mint any credit. Spending an already available token is still possible. -/
theorem backward {r : Row} {now : Int} (back : now ≤ r.updated) (ok : r.credit ≤ capacity) :
    refill (some r) now = r := by
  have zero : (now - r.updated).toNat = 0 := by omega
  simp [refill, Int.max_eq_right back, zero, Nat.min_eq_right ok]

/-- All durable changes, including a silently recovered successor, in
reservation order. No artificial reset at a session or interval boundary. -/
inductive Debits : Bucket → List Int → Bucket → Prop where
  | nil (b) : Debits b [] b
  | cons {b t r ts c} (paid : charge? b t = some r) (tail : Debits (some r) ts c) :
      Debits b (t :: ts) c

/-- Credit that could be available through `hi`, ignoring subsequent caps. -/
def remaining (hi : Int) : Bucket → Nat
  | none => 0
  | some r => r.credit + (hi - r.updated).toNat

private theorem first {b t r} (paid : charge? b t = some r) (hi : Int) :
    period + remaining hi (some r) ≤ capacity + (hi - t).toNat := by
  obtain ⟨stamp, cost⟩ := charged_iff.mp paid
  simp only [remaining, refill] at stamp cost ⊢
  omega

private theorem later {a t r hi} (paid : charge? (some a) t = some r) (upper : t ≤ hi) :
    period + remaining hi (some r) ≤ remaining hi (some a) := by
  obtain ⟨stamp, cost⟩ := charged_iff.mp paid
  simp only [remaining, refill, Option.getD_some] at stamp cost ⊢
  omega

/-- Every further debit consumes at least a period of the available budget.
This remains true even if `hi` is *below* the initial high-water mark. -/
theorem Debits.budget {a ts b hi} (h : Debits (some a) ts b) (upper : ∀ t ∈ ts, t ≤ hi) :
    ts.length * period + remaining hi b ≤ remaining hi (some a) := by
  induction ts generalizing a with
  | nil => cases h; simp
  | cons t ts ih =>
    cases h with
    | cons paid tail =>
      obtain ⟨head, rest⟩ := List.forall_mem_cons.mp upper
      have one := later paid head
      have more := ih tail rest
      rw [List.length_cons, Nat.succ_mul]
      omega

/-- Only forward displacement from the first debit matters. Later samples
can move arbitrarily far backwards. An elapsed-time interpretation requires
a separate bound on the clock's forward jumps over the interval. -/
def Within (d : Nat) : List Int → Prop
  | [] => True
  | t :: ts => ∀ u ∈ ts, u ≤ t + d

theorem Within.of_interval {lo : Int} {d : Nat} {ts : List Int}
    (clock : ∀ t ∈ ts, lo ≤ t ∧ t ≤ lo + d) : Within d ts := by
  cases ts with
  | nil => trivial
  | cons t ts =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp clock
    intro u hu
    have := rest u hu
    omega

/-- The first refill is capped regardless of prehistory. The remaining
budget telescopes without rounding the increments to whole seconds. -/
theorem Debits.bound {a ts b d} (h : Debits a ts b) (clock : Within d ts) :
    ts.length ≤ burst + d / period := by
  cases h with
  | nil => simp
  | @cons b t r ts c paid tail =>
    have start := first paid (t + d)
    have rest := tail.budget (hi := t + d) clock
    have used : (t :: ts).length * period ≤ burst * period + d := by
      rw [List.length_cons, Nat.succ_mul]
      unfold capacity at start
      omega
    have whole : (t :: ts).length - burst ≤ d / period := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < period)).mpr
      rw [Nat.sub_mul]; omega
    omega

theorem Debits.append {a xs b ys c} (left : Debits a xs b) (right : Debits b ys c) :
    Debits a (xs ++ ys) c := by
  induction left with
  | nil => exact right
  | cons paid _ ih => exact .cons paid (ih right)

theorem exhaust : Debits none (List.replicate burst 0) (some ⟨0, 0⟩) := by
  change Debits none [0,0,0,0,0,0,0,0] _
  repeat' refine Debits.cons rfl ?_
  exact .nil _

private theorem spaced (n : Nat) (t : Int) :
    ∃ ts b, Debits (some ⟨t, 0⟩) ts b ∧ ts.length = n ∧ ts.Pairwise (· ≤ ·) ∧
      ∀ x ∈ ts, t < x ∧ x ≤ t + ↑(n * period) := by
  induction n generalizing t with
  | zero => exact ⟨[], _, .nil _, rfl, .nil, by simp⟩
  | succ n ih =>
    obtain ⟨ts, b, tail, len, sorted, range⟩ := ih (t + period)
    have pos : 0 < period := by decide
    have step : charge? (some ⟨t, 0⟩) (t + period) = some ⟨t + period, 0⟩ := by
      apply charged_iff.mpr
      have room : period ≤ capacity := by decide
      simp only [refill, Option.getD_some]
      omega
    refine ⟨_, b, .cons step tail, by simp [len],
      .cons (fun x hx => Int.le_of_lt (range x hx).1) sorted, ?_⟩
    rw [Nat.succ_mul]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · omega
    · have := range x mem; omega

/-- No smaller uniform bound, even on monotone samples: take the whole
burst at zero and spend exactly one more at each full period. -/
theorem sharp (d : Nat) :
    ∃ ts b, Debits none ts b ∧ ts.length = burst + d / period ∧ ts.Pairwise (· ≤ ·) ∧
      ∀ t ∈ ts, 0 ≤ t ∧ t ≤ d := by
  obtain ⟨ts, b, h, len, sorted, range⟩ := spaced (d / period) 0
  refine ⟨_, b, exhaust.append h, by simp [len], ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨by simp, sorted, ?_⟩
    intro x hx y hy
    have := (List.mem_replicate.mp hx).2
    have := range y hy
    omega
  · intro x hx
    rcases List.mem_append.mp hx with head | tail
    · have := (List.mem_replicate.mp head).2; omega
    · have := range x tail
      have := Nat.div_mul_le_self d period
      omega

/-- The first and last readings alone do not suffice. A two-second jump
followed by a return to zero pays for two extra admissions, not zero. -/
theorem endpoint_counterexample :
    Debits none (List.replicate burst 0 ++ [2_000_000_000, 0]) (some ⟨2_000_000_000, 0⟩) := by
  apply exhaust.append
  exact .cons rfl (.cons rfl (.nil _))

end FormLang.Sys.KResident.Rate
