import FormLang.Runtime

/-! Proof-based memory admission. The observation relation is supplied by the
specification author, never by a candidate. It must expose *attempts*, including
faulting operations and finite prefixes of nonterminating runs. This module is
not a proof that a particular backend supplies such a relation. -/
namespace FormLang.Experiments.MemoryAdmission
open FormLang.Runtime

inductive Op where | read | write | free
  deriving DecidableEq

/-- A sequential allocation instance. Token identity must be fresh across reuse
of an address; `live` and initialization describe the state BEFORE the event. -/
structure Region where
  token : Nat
  base : Nat
  size : Nat
  live : Bool
  readable : Bool
  writable : Bool
  releasable : Bool
  initialized : Nat → Prop

structure Attempt where
  region : Region
  viaToken : Nat
  addr : Nat
  width : Nat
  align : Nat
  op : Op

/-- Bounds use mathematical addresses, not a wrapping machine addition.
`limit` is the end-exclusive machine address limit. The semantics supplies the
actual instruction's width/alignment, authority, provenance and region. -/
def Valid (limit : Nat) (e : Attempt) : Prop :=
  e.region.live = true ∧ e.viaToken = e.region.token ∧
  e.region.base + e.region.size ≤ limit ∧
  match e.op with
  | .free => e.region.releasable = true ∧ e.addr = e.region.base
  | op => 0 < e.width ∧ 0 < e.align ∧ e.addr % e.align = 0 ∧
    e.region.base ≤ e.addr ∧ e.addr + e.width ≤ e.region.base + e.region.size ∧
    match op with
    | .read => e.region.readable = true ∧ ∀ i < e.width, e.region.initialized (e.addr + i)
    | .write => e.region.writable = true
    | .free => False

structure Semantics where
  Case : Type
  limit : Nat
  /-- Union of observations over every permitted execution from this case. -/
  attempted : Case → Artifact → Attempt → Prop

def Safe (s : Semantics) (a : Artifact) : Prop :=
  ∀ i e, s.attempted i a e → Valid s.limit e

/-- A final-state postcondition cannot erase an unsafe intermediate attempt. -/
theorem rejectsBadPrefix {s : Semantics} {a : Artifact} {i e}
    (step : s.attempted i a e) (bad : ¬ Valid s.limit e) : ¬ Safe s a :=
  fun cert => bad (cert i e step)

theorem rejectsStale {s : Semantics} {a : Artifact} {i e}
    (step : s.attempted i a e) (stale : e.viaToken ≠ e.region.token) : ¬ Safe s a :=
  rejectsBadPrefix step (fun h => stale h.2.1)

/-- Both the candidate and every competitor must be correct AND memory safe.
Safety is a proposition about final bytes, not a transformation of those bytes. -/
def checked (p : Policy) (s : Semantics) : Policy :=
  ⟨fun a => p.correct a ∧ Safe s a, p.cycles⟩

/-- Any new byte string implementing the task safely is a legal competitor,
regardless of reordering, aliasing, syntactic form or proof strategy. -/
theorem competitor_iff (p : Policy) (s : Semantics) (a : Artifact) :
    (checked p s).correct a ↔ p.correct a ∧ Safe s a := Iff.rfl

/-- A behavior-correct, safe replacement no more expensive than a certified
optimum is itself certifiable, without retaining the original access order. -/
theorem replaceOptimal {p : Policy} {s : Semantics} {old new : Artifact}
    (cert : Certificate (checked p s) old) (correct : p.correct new)
    (safe : Safe s new) (cost : p.cycles new ≤ p.cycles old) :
    Certificate (checked p s) new :=
  ⟨⟨correct, safe⟩, fun other ok => Nat.le_trans cost (cert.fastest other ok)⟩

/-- A strictly cheaper safe implementation refutes rather than gets excluded
by an existing claim of optimality. -/
theorem fasterRefutes {p : Policy} {s : Semantics} {old new : Artifact}
    (correct : p.correct new) (safe : Safe s new) (less : p.cycles new < p.cycles old) :
    ¬ Certificate (checked p s) old := rejectsSlower (p := checked p s) ⟨correct, safe⟩ less

/-- A simulation can map each new access to a valid old access (in any order),
or prove the new access directly. No one-to-one correspondence is required. -/
theorem safeBySimulation {s : Semantics} {old new : Artifact} (h : Safe s old)
    (sim : ∀ i e, s.attempted i new e → Valid s.limit e ∨
      ∃ j f, s.attempted j old f ∧ (Valid s.limit f → Valid s.limit e)) : Safe s new := by
  intro i e he
  rcases sim i e he with ok | ⟨j, f, seen, transfer⟩
  · exact ok
  · exact transfer (h j f seen)

/-- The per-case multi-metric comparison used by `Released.pareto`, with
memory safety required of every correct competitor. -/
def Frontier {M : Type} (p : Policy) (s : Semantics) (cost : Artifact → M → Nat)
    (a : Artifact) : Prop := (checked p s).correct a ∧
  ∀ b, (checked p s).correct b → (∀ m, cost b m ≤ cost a m) → ∀ m, ¬ cost b m < cost a m

theorem replaceFrontier {M : Type} {p : Policy} {s : Semantics} {cost : Artifact → M → Nat}
    {old new : Artifact} (h : Frontier p s cost old) (ok : p.correct new) (safe : Safe s new)
    (weak : ∀ m, cost new m ≤ cost old m) : Frontier p s cost new := by
  refine ⟨⟨ok, safe⟩, ?_⟩
  intro b hb le m lt
  exact h.2 b hb (fun k => Nat.le_trans (le k) (weak k)) m (Nat.lt_of_lt_of_le lt (weak m))

end FormLang.Experiments.MemoryAdmission
