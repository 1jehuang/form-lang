import FormLang.Sys.KResidentFraming

/-!
# Completed resident service histories

The finite account table is a representation of the session bank. Each
record includes the account *after that step*, not merely a final snapshot.
Owner observations include these balances but exclude timing, global ticket
numbers, round boundaries, and every other owner's traffic.
-/
namespace FormLang.Sys.KResident
open KService KServiceSession

private theorem bank_store (i : Nat) (a : Account) (xs : Store) :
    bank (store i a xs) = fun j => if j = i then a else bank xs j := by
  funext j
  induction xs with
  | nil =>
    by_cases ji : j = i
    · subst j; simp [bank, store]
    · simp [bank, store, List.lookup_cons, ji, beq_eq_false_iff_ne.mpr ji]
  | cons p xs ih =>
    obtain ⟨k,b⟩ := p
    by_cases ik : i = k
    · subst k
      by_cases ji : j = i
      · subst j; simp [bank, store]
      · simp [bank, store, List.lookup_cons, ji, beq_eq_false_iff_ne.mpr ji]
    · by_cases jk : j = k
      · subst j; simp [bank, store, ik, Ne.symm ik]
      · simpa [bank, store, ik, List.lookup_cons, beq_eq_false_iff_ne.mpr jk] using ih

theorem serve_step (xs : Store) (f : Frame) :
    Step (bank xs) f (serve xs f).1 (bank (serve xs f).2) := by
  cases ok : f.decode with
  | none => simp only [serve, ok]; exact .malformed ok
  | some q =>
    obtain ⟨_, call⟩ := KTrace.Call.total (bank xs q.owner) q
    have step := Step.decoded ok call
    rw [call.refines] at step
    simp only [serve, ok, bank_store]
    exact step

/-- The global count advances on every step, whether or not the owner's
service ticket is consumed. Each post-account belongs to the selected owner. -/
inductive History : Nat → Bank → List Entry → Nat → Bank → Prop where
  | nil (n s) : History n s [] n s
  | cons {n s f r t es m u} (step : Step s f r t) (tail : History (n+1) t es m u) :
      History n s (⟨f, n+1, r, t f.owner⟩::es) m u

def Entry.receipt (e : Entry) := (e.frame.owner, e.response)

theorem History.refines {n s es m u} (tr : History n s es m u) :
    Run s (es.map Entry.frame) (es.map Entry.receipt) u := by
  induction tr with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step ih

theorem History.append {n s xs k t ys m u} (x : History n s xs k t) (y : History k t ys m u) :
    History n s (xs ++ ys) m u := by
  induction x with
  | nil => exact y
  | cons step _ ih => exact .cons step (ih y)

theorem History.numbers {n s es m u} (tr : History n s es m u) :
    m = n + es.length ∧ es.map Entry.number = List.range' (n+1) es.length := by
  induction tr with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih =>
    rw [List.length_cons, List.range'_succ, List.map_cons, ih.2]
    exact ⟨by rw [ih.1, Nat.add_right_comm, Nat.add_assoc], rfl⟩

theorem deliver_history (n : Nat) (xs : Store) (fs : List Frame) :
    History n (bank xs) (deliver n xs fs).1 (n + fs.length) (bank (deliver n xs fs).2) := by
  induction fs generalizing n xs with
  | nil => exact .nil _ _
  | cons f fs ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact .cons (serve_step xs f) (ih (n+1) (serve xs f).2)

theorem play_history (s : State) (b : Batch) :
    History s.count (bank s.accounts) (play s b).entries
      (play s b).after.count (bank (play s b).after.accounts) := by
  have tr := deliver_history s.count s.accounts (b.frames s)
  rw [show (b.frames s).length = (b.order s).length by simp [Batch.frames]] at tr
  exact tr

theorem Dialogue.history {h s bs out rounds es u} (d : Dialogue h s bs out rounds es u) :
    History s.count (bank s.accounts) es u.count (bank u.accounts) := by
  induction d with
  | stop => exact .nil _ _
  | turn _ _ ih => exact (play_history _ _).append ih

theorem Session.history {input output h rounds es u} (run : Session input output h rounds es u) :
    History 0 (bank h.accounts) es u.count (bank u.accounts) := by
  cases run with | run _ d => exact d.history

theorem Session.refines {input output h rounds es u} (run : Session input output h rounds es u) :
    Run (bank h.accounts) (es.map Entry.frame) (es.map Entry.receipt) (bank u.accounts) :=
  run.history.refines

private theorem untouched {s f r t i} (step : Step s f r t) (ne : i ≠ f.owner) : t i = s i := by
  cases step with
  | malformed => rfl
  | decoded ok _ => simp [KTrace.update, (Frame.bounds ok).1, ne]

private def localStep (a : Account) (f : Frame) : Response × Account :=
  match f.decode with
  | none => (.rejected, a)
  | some q => dispatch KInvoke.engine a q

private theorem selected {s f r t} (step : Step s f r t) :
    (r, t f.owner) = localStep (s f.owner) f := by
  cases step with
  | malformed bad => simp [localStep, bad]
  | decoded ok call => simp [localStep, ok, KTrace.update, call.refines, (Frame.bounds ok).1]

def owned (i : Nat) (es : List Entry) := es.filter fun e => i == e.frame.owner

def observation (i : Nat) (es : List Entry) (u : Bank) :=
  ((owned i es).map (fun e => (e.response, e.post)), u i)

private def simulate (a : Account) : List Frame → List (Response × Account) × Account
  | [] => ([], a)
  | f::fs =>
    let one := localStep a f
    let rest := simulate one.2 fs
    (one::rest.1, rest.2)

private theorem purge {n s es m u} (tr : History n s es m u) (i : Nat) :
    observation i es u = simulate (s i) ((owned i es).map Entry.frame) := by
  induction tr with
  | nil => rfl
  | @cons n s f r t es m u step _ ih =>
    by_cases eq : i = f.owner
    · subst i
      simp only [observation, owned, List.filter_cons, beq_self_eq_true, ↓reduceIte,
        List.map_cons, simulate, ← selected step] at ih ⊢
      rw [← ih]
    · simp only [observation, owned, List.filter_cons, beq_eq_false_iff_ne.mpr eq,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact (untouched step eq) ▸ ih

/-- Other owners may differ arbitrarily, including their number of replies.
The selected owner's own service frames and initial account fix every value,
post-epoch and post-fuel observation, including malformed submissions. -/
theorem History.noninterference {n s es m t n2 s2 fs m2 t2 i}
    (a : History n s es m t) (b : History n2 s2 fs m2 t2)
    (initial : s i = s2 i)
    (visible : (owned i es).map Entry.frame = (owned i fs).map Entry.frame) :
    observation i es t = observation i fs t2 := by
  rw [purge a, purge b, initial, visible]

theorem Session.noninterference {a b h rs es u c d k ss fs v i}
    (left : Session a b h rs es u) (right : Session c d k ss fs v)
    (initial : bank h.accounts i = bank k.accounts i)
    (visible : (owned i es).map Entry.frame = (owned i fs).map Entry.frame) :
    observation i es (bank u.accounts) = observation i fs (bank v.accounts) :=
  left.history.noninterference right.history initial visible

theorem History.split {n s xs ys m u} (tr : History n s (xs ++ ys) m u) :
    ∃ t, History n s xs (n + xs.length) t ∧ History (n + xs.length) t ys m u := by
  induction xs generalizing n s with
  | nil => exact ⟨_, .nil _ _, tr⟩
  | cons e xs ih =>
    cases tr with
    | cons step rest =>
      obtain ⟨t, before, after⟩ := ih rest
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      exact ⟨t, .cons step before, after⟩

def Entry.charge (e : Entry) : Nat :=
  match e.frame.decode with
  | none => 0
  | some q => KServiceLedger.charge q e.response

private theorem debit {s f r t} (step : Step s f r t) (n : Nat) :
    (t f.owner).fuel + (Entry.mk f n r (t f.owner)).charge = (s f.owner).fuel ∧
    (t f.owner).epoch = (s f.owner).epoch + KServiceLedger.tickets r := by
  cases step with
  | malformed bad => simp [Entry.charge, bad, KServiceLedger.tickets]
  | @decoded q out ok call =>
    have tr := KTrace.Trace.cons (i := q.owner) (s := s) call (.nil _)
    have one := KServiceLedger.prefix_conservation (xs := [q]) (ys := []) tr
    rw [tr.refines] at one
    simp [KServiceLedger.bank, observe, applyOne] at one
    simpa [Entry.charge, ok, KTrace.update, ← (Frame.bounds ok).1, call.refines] using one

/-- Also applies to the history cut at any prefix with `History.split`.
Invalid programs pay for every byte. Cancellation spends only an epoch.
Rejected packets spend neither, but still have a numbered response. -/
theorem History.accounting {n s es m u} (tr : History n s es m u) (i : Nat) :
    (u i).fuel + ((owned i es).map Entry.charge).sum = (s i).fuel ∧
    (u i).epoch = (s i).epoch + ((owned i es).map fun e => KServiceLedger.tickets e.response).sum := by
  induction tr with
  | nil => exact ⟨rfl, rfl⟩
  | @cons n s f r t es m u step _ ih =>
    by_cases eq : i = f.owner
    · subst i
      have one := debit step (n+1)
      simp only [owned, List.filter_cons, beq_self_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons] at ih ⊢
      omega
    · simp only [owned, List.filter_cons, beq_eq_false_iff_ne.mpr eq,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact (untouched step eq) ▸ ih

private theorem selected_fits {s f r t} (step : Step s f r t) (fit : fits (s f.owner)) :
    fits (t f.owner) := by
  rw [show t f.owner = (localStep (s f.owner) f).2 from congrArg Prod.snd (selected step)]
  unfold localStep
  split
  · exact fit
  · unfold dispatch
    split
    · exact fit
    · split
      · unfold fits at *; dsimp only; omega
      · split
        · exact fit
        · unfold fits at *; dsimp only; omega

theorem History.bounded {n s es m u} (tr : History n s es m u) (initial : ∀ i, fits (s i)) :
    (∀ e ∈ es, fits e.post) ∧ ∀ i, fits (u i) := by
  induction tr with
  | nil => exact ⟨by simp, initial⟩
  | @cons n s f r t es m u step _ ih =>
    have valid (i) : fits (t i) := by
      by_cases eq : i = f.owner
      · subst i; exact selected_fits step (initial _)
      · rw [untouched step eq]; exact initial _
    exact ⟨List.forall_mem_cons.mpr ⟨valid _, (ih valid).1⟩, (ih valid).2⟩

theorem Session.bounded {input output h rounds es u} (run : Session input output h rounds es u) :
    (∀ e ∈ es, fits e.post) ∧ ∀ i, fits (bank u.accounts i) := by
  apply run.history.bounded
  cases run with
  | run valid _ =>
    intro i
    unfold bank
    cases found : h.accounts.lookup i with
    | none => exact ⟨by decide, by decide⟩
    | some a =>
      obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp found
      exact valid.balances (i,a) (by rw [eq]; simp)

#print axioms History.noninterference
#print axioms Session.noninterference
end FormLang.Sys.KResident
