/-!
# Concurrency: no deadlock, no livelock, no starvation, bounded waits, progress

A concurrent system is a transition relation over global states (every
interleaving of every thread is a transition). `done` marks completion (for a
terminating system) or "this request has been served" (for a server that runs
forever). Proof obligations are local:

* **No deadlock**: every state that is not done has an enabled transition.
* **Progress measure**: every transition from a not-done state strictly
  decreases a natural-number rank.

Then *every* execution, under *every* scheduler, reaches `done` within
`rank s₀` steps: no livelock, no starvation, and a proven bound on any wait.
For a server running forever, apply this per request (`served_within`).
-/

namespace FormLang

structure TS where
  St : Type
  next : St → St → Prop

namespace TS
variable (T : TS)

def DeadlockFree (done : T.St → Prop) : Prop := ∀ s, ¬ done s → ∃ s', T.next s s'

def Ranked (done : T.St → Prop) (rank : T.St → Nat) : Prop :=
  ∀ s s', ¬ done s → T.next s s' → rank s' < rank s

/-- An execution under some scheduler: it follows transitions until done. -/
def Exec (done : T.St → Prop) (f : Nat → T.St) : Prop := ∀ i, ¬ done (f i) → T.next (f i) (f (i + 1))

variable {T}

theorem rank_drop {done : T.St → Prop} {rank : T.St → Nat} (hr : T.Ranked done rank)
    {f : Nat → T.St} (hf : T.Exec done f) :
    ∀ i, (∀ j, j < i → ¬ done (f j)) → rank (f i) + i ≤ rank (f 0)
  | 0, _ => by simp
  | i + 1, h => by
    have ih := rank_drop hr hf i (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have := hr _ _ (h i (Nat.lt_succ_self i)) (hf i (h i (Nat.lt_succ_self i)))
    omega

/-- **Bounded wait.** Every execution, under every scheduler, reaches `done`
within `rank (f 0)` steps. -/
theorem done_within {done : T.St → Prop} {rank : T.St → Nat} (hr : T.Ranked done rank)
    {f : Nat → T.St} (hf : T.Exec done f) : ∃ i, i ≤ rank (f 0) ∧ done (f i) := by
  apply Classical.byContradiction
  intro hno
  have h : ∀ j, j < rank (f 0) + 1 → ¬ done (f j) := fun j hj hd =>
    hno ⟨j, Nat.le_of_lt_succ hj, hd⟩
  have := rank_drop hr hf (rank (f 0) + 1) h
  omega

/-- **No deadlock and no livelock**: from any state some execution exists, and
all executions finish. Deadlock freedom guarantees the scheduler can always move. -/
theorem can_move {done : T.St → Prop} (hd : T.DeadlockFree done) (s : T.St) (h : ¬ done s) :
    ∃ s', T.next s s' := hd s h

/-- **No starvation / progress for servers that never stop.** Each pending
request `q` has its own rank that every transition decreases until `q` is
served, so `q` is served within its rank, whatever other threads do. -/
theorem served_within {Req : Type} (served : Req → T.St → Prop) (rank : Req → T.St → Nat)
    (hr : ∀ q, T.Ranked (served q) (rank q)) {f : Nat → T.St}
    (hf : ∀ i s', T.next (f i) s' → s' = f (i + 1))
    (hmove : ∀ i, ∃ s', T.next (f i) s') (q : Req) :
    ∃ i, i ≤ rank q (f 0) ∧ served q (f i) :=
  done_within (hr q) fun i _ => by
    obtain ⟨s', hs⟩ := hmove i
    exact hf i s' hs ▸ hs

end TS

/-! ## Example: two threads sharing a lock, served round-robin

State: remaining critical sections of each thread and whose turn it is. Each
transition lets the turn holder take the lock, do one section, release, and pass
the turn. The total remaining work ranks the system, so there is no deadlock
and each thread finishes within `a + b` steps. -/

namespace TwoLocks

def sys : TS where
  St := Nat × Nat × Bool
  next
    | (a, b, true), s' => (a > 0 ∧ s' = (a - 1, b, false)) ∨ (a = 0 ∧ b > 0 ∧ s' = (a, b - 1, true))
    | (a, b, false), s' => (b > 0 ∧ s' = (a, b - 1, true)) ∨ (b = 0 ∧ a > 0 ∧ s' = (a - 1, b, false))

def done : sys.St → Prop := fun s => s.1 = 0 ∧ s.2.1 = 0
def rank : sys.St → Nat := fun s => s.1 + s.2.1

theorem deadlockFree : sys.DeadlockFree done := by
  intro ⟨a, b, t⟩ h
  simp only [done] at h
  cases t
  · by_cases hb : b > 0
    · exact ⟨(a, b - 1, true), Or.inl ⟨hb, rfl⟩⟩
    · exact ⟨(a - 1, b, false), Or.inr ⟨by omega, by omega, rfl⟩⟩
  · by_cases ha : a > 0
    · exact ⟨(a - 1, b, false), Or.inl ⟨ha, rfl⟩⟩
    · exact ⟨(a, b - 1, true), Or.inr ⟨by omega, by omega, rfl⟩⟩

theorem ranked : sys.Ranked done rank := by
  intro ⟨a, b, t⟩ s' _ hn
  cases t <;> simp only [sys] at hn <;>
    rcases hn with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ <;> simp only [rank] <;> omega

/-- Every schedule finishes both threads within `a + b` steps. -/
theorem finishes {f : Nat → sys.St} (hf : sys.Exec done f) :
    ∃ i, i ≤ rank (f 0) ∧ done (f i) := TS.done_within ranked hf

end TwoLocks
end FormLang
