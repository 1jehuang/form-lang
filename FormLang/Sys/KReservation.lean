import FormLang.Sys.KService

/-!
# Durable lane reservations

The trusted anchor holds old/new state digests. Here a digest is represented
by its account projection: assume authentic, collision-free comparisons, a
stable per-account lock, and atomic durable publication before external use.
Other fields such as lane identity and rate limits are erased. Model even an
arbitrary offline SQLite substitution, never a rollback of the anchor itself.
A grant is authorization, not a guarantee of execution or response delivery.
-/
namespace FormLang.Sys.KReservation
open KService

structure State where
  db : Account
  old : Account
  next : Account

def settled (a : Account) : State := ⟨a,a,a⟩

def debit (a : Account) (n : Nat) : Account := ⟨a.epoch + 1,a.fuel - n⟩

/-- An unobserved crash can settle either matching endpoint, but cannot grant.
Grant combines the final durable publication with permission to execute. -/
inductive Step : State → Option (Nat × Nat) → State → Prop where
  | prepare {a n} : n ≤ a.fuel → a.epoch < 2^64-1 →
      Step (settled a) none ⟨a,a,debit a n⟩
  | commit {a b} : Step ⟨a,a,b⟩ none ⟨b,a,b⟩
  | restore {s} (db : Account) : Step s none {s with db}
  | recover {s} : s.db = s.old ∨ s.db = s.next → Step s none (settled s.db)
  | grant {a n} : n ≤ a.fuel → Step ⟨debit a n,a,debit a n⟩ (some (a.epoch,n)) (settled (debit a n))

/-- Chronological authorization list, ignoring internal steps. -/
inductive History : State → List (Nat × Nat) → State → Prop where
  | nil (s) : History s [] s
  | silent {s t u xs} : Step s none t → History t xs u → History s xs u
  | grant {s t u xs e n} : Step s (some (e,n)) t → History t xs u → History s ((e,n)::xs) u

def Ordered (s : State) := s.old.epoch ≤ s.next.epoch ∧ s.next.fuel ≤ s.old.fuel

private theorem quiet {s t} (h : Step s none t) (a : Ordered s) :
    Ordered t ∧ s.old.epoch ≤ t.old.epoch ∧ t.old.fuel ≤ s.old.fuel := by
  cases h with
  | recover eq => rcases eq with e|e <;> simp [Ordered,settled,e] <;> exact a
  | prepare => simp [Ordered,settled,debit]
  | commit | restore => exact ⟨a,Nat.le_refl _,Nat.le_refl _⟩

/-- Skipped epochs and lost replies are allowed. Regaining fuel, double
spending a ticket, or issuing a ticket older than the anchor are not. -/
theorem safety {s t xs} (h : History s xs t) (a : Ordered s) :
    (∀ x ∈ xs, s.old.epoch ≤ x.1) ∧ xs.Pairwise (fun x y => x.1 < y.1) ∧
    (xs.map Prod.snd).sum + t.old.fuel ≤ s.old.fuel := by
  induction h with
  | nil => simp
  | silent st _ ih =>
    obtain ⟨o,e,f⟩ := quiet st a
    obtain ⟨l,p,b⟩ := ih o
    exact ⟨fun x hx => Nat.le_trans e (l x hx),p,Nat.le_trans b f⟩
  | grant st _ ih =>
    cases st with
    | @grant account cost affordable =>
      obtain ⟨l,p,b⟩ := ih (by simp [Ordered,settled])
      simp only [settled,debit] at l b
      rw [List.pairwise_cons,List.map_cons,List.sum_cons]
      refine ⟨?_,⟨fun x hx => l x hx,p⟩,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_succ _) (l x tail)
      · simp only; omega

theorem restored_stale {a old : Account} (lt : old.epoch < a.epoch) :
    ¬ Step ⟨old,a,a⟩ none (settled old) := by
  intro st
  have q := quiet st (by simp [Ordered])
  exact Nat.not_le_of_gt lt q.2.1

theorem authorized (a : Account) (n : Nat) (hn : n ≤ a.fuel) (he : a.epoch < 2^64-1) :
    History (settled a) [(a.epoch,n)] (settled (debit a n)) :=
  .silent (.prepare hn he) (.silent .commit (.grant (.grant hn) (.nil _)))

end FormLang.Sys.KReservation
