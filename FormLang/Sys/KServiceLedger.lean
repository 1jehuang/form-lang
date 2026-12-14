import FormLang.Sys.KTrace

/-!
# Per-tenant ledger across completed invocations

`bank` threads the trusted volatile accounts through an arbitrary finite history.
`prefix_conservation` reconciles each intermediate balance against receipts from
one compiled trace, without assuming that the suffix is empty. Fuel measures
submitted guest bytes, not invocation count, host work, or time. Persistence
here requires the host to retain the updated bank, not restart from a snapshot.
-/
namespace FormLang.Sys.KServiceLedger
open KService KInvoke

/-- The bank after the given requests, including requests invisible to an observer. -/
def bank (s : Bank) (qs : List Request) : Bank :=
  qs.foldl (fun b q => (applyOne engine b q).2) s

theorem bank_append (s : Bank) (xs ys : List Request) :
    bank s (xs ++ ys) = bank (bank s xs) ys := List.foldl_append

private theorem observed (s : Bank) (qs : List Request) (i : Nat) :
    (observe engine i s qs).2 = bank s qs i := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    rw [observe]
    split <;> exact ih _

theorem final_account {i s qs out} (h : KTrace.Trace i s qs out) :
    out.2 = bank s qs i := by rw [h.refines, observed]

theorem frame (s : Bank) (qs : List Request) (i : Nat)
    (other : ∀ q ∈ qs, i ≠ q.owner) : bank s qs i = s i := by
  rw [← observed, purge, List.filter_eq_nil_iff.mpr]
  · rfl
  · simpa using other

/-- Invalid programs cost the full submission. Revocation spends only a ticket. -/
def charge (q : Request) : Response → Nat
  | .rejected | .cancelled => 0
  | .invalid | .result _ => q.code.length

def tickets : Response → Nat
  | .rejected => 0
  | _ => 1

private theorem step (a : Account) (q : Request) :
    let out := dispatch engine a q
    out.2.fuel + charge q out.1 = a.fuel ∧ out.2.epoch = a.epoch + tickets out.1 := by
  unfold dispatch
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  next h =>
    have enough : q.code.length ≤ a.fuel := Nat.le_of_not_gt (fun e => h (.inr e))
    cases engine q.input q.code <;> exact ⟨Nat.sub_add_cancel enough,rfl⟩

private theorem reconcile (a : Account) (xs ys : List Request) :
    let rs := (localTrace engine a (xs ++ ys)).1.take xs.length
    let b := (localTrace engine a xs).2
    rs.length = xs.length ∧ b.fuel + (xs.zipWith charge rs).sum = a.fuel ∧
      b.epoch = a.epoch + (rs.map tickets).sum := by
  induction xs generalizing a with
  | nil => simp [localTrace]
  | cons q xs ih =>
    obtain ⟨len,f,e⟩ := ih (dispatch engine a q).2
    obtain ⟨sf,se⟩ := step a q
    simp only [List.cons_append, localTrace, List.length_cons, List.take_succ_cons,
      List.zipWith_cons_cons, List.sum_cons, List.map_cons]
    exact ⟨congrArg Nat.succ len, by omega, by omega⟩

/-- All visible requests in a prefix have receipts, with exact byte and ticket totals. -/
theorem prefix_conservation {i s xs ys out} (h : KTrace.Trace i s (xs ++ ys) out) :
    let qs := xs.filter (fun q => i == q.owner)
    let rs := out.1.take qs.length
    rs.length = qs.length ∧
      (bank s xs i).fuel + (qs.zipWith charge rs).sum = (s i).fuel ∧
      (bank s xs i).epoch = (s i).epoch + (rs.map tickets).sum := by
  rw [h.refines, ← observed, purge, purge, List.filter_append]
  exact reconcile _ _ _

theorem rejected_unchanged (s : Bank) (q : Request)
    (h : (applyOne engine s q).1 = .rejected) : (applyOne engine s q).2 = s := by
  change (dispatch engine (s q.owner) q).1 = _ at h
  have same : (dispatch engine (s q.owner) q).2 = s q.owner := by
    have balance := step (s q.owner) q
    simp only [h,charge,tickets,Nat.add_zero] at balance
    exact congr (congrArg Account.mk balance.2) balance.1
  funext i
  by_cases e : i = q.owner <;> simp [applyOne, e, same]

/-- Even a different payload cannot redeem a stale ticket later. -/
theorem stale_after (s : Bank) (qs : List Request) (q : Request)
    (old : q.epoch < (s q.owner).epoch) :
    applyOne engine (bank s qs) q = (.rejected,bank s qs) := by
  have late : q.epoch < (bank s qs q.owner).epoch := by
    rw [← observed, purge]
    exact Nat.lt_of_lt_of_le old (trace_budget engine _ _).2
  have denied : (applyOne engine (bank s qs) q).1 = .rejected :=
    congrArg Prod.fst (stale engine _ _ late)
  exact Prod.ext denied (rejected_unchanged _ _ denied)

theorem no_replay (s : Bank) (q : Request) (qs : List Request)
    (ok : (applyOne engine s q).1 ≠ .rejected) :
    applyOne engine (bank s (q :: qs)) q = (.rejected,bank s (q :: qs)) := by
  have denied : (applyOne engine (bank s (q :: qs)) q).1 = .rejected := by
    change (dispatch engine (bank s (q :: qs) q.owner) q).1 = _
    rw [← observed]
    simp only [purge, List.filter_cons, beq_self_eq_true, ↓reduceIte, localTrace]
    rw [KService.no_replay engine _ q _ ok]
  exact Prod.ext denied (rejected_unchanged _ _ denied)

/-- Empty programs are successful even at zero fuel, until the epoch ceiling. -/
theorem empty_free (a : Account) (i : Nat) (x : UInt8) (room : a.epoch < 2^64-1) :
    dispatch engine a ⟨i,a.epoch,x,[],false⟩ = (.result x,⟨a.epoch+1,a.fuel⟩) := by
  simp [dispatch,Nat.not_le_of_lt room,engine,KGuest.interpret]

end FormLang.Sys.KServiceLedger
