import FormLang.Sys.KServiceMailboxBounds

/-!
# The invocation stream of a committed mailbox session

A frame always has its tagged receipt, but only an admitted request contributes
an invocation. Cancellation can advance an epoch without running a guest. Keep
that bank transition, and keep the very same receipt in both streams on an
invocation. This is a logical projection, not an implementation of ingress.
-/
namespace FormLang.Architecture.ServicePilotMailAdmission
open Sys Sys.KService Sys.KServiceSession

def answer (q : KService.Request) : KService.Response :=
  (KInvoke.engine q.input q.code).elim .invalid KService.Response.result

/-- The session with a second, order-preserving stream of guest calls and replies. -/
inductive Filter : Bank → List Frame → List (Nat × Response) → Bank →
    List Request → List Response → Prop where
  | nil (s) : Filter s [] [] s [] []
  | malformed {s f fs rs t qs ans} (bad : f.decode = none) (rest : Filter s fs rs t qs ans) :
      Filter s (f :: fs) ((f.owner, .rejected) :: rs) t qs ans
  | denied {s f q r b fs rs t qs ans} (ok : f.decode = some q)
      (no : KTrace.admit (s q.owner) q = false) (step : Step s f r b)
      (rest : Filter b fs rs t qs ans) :
      Filter s (f :: fs) ((f.owner, r) :: rs) t qs ans
  | invoke {s f q r b fs rs t qs ans} (ok : f.decode = some q)
      (yes : KTrace.admit (s q.owner) q = true) (step : Step s f r b)
      (rest : Filter b fs rs t qs ans) :
      Filter s (f :: fs) ((f.owner, r) :: rs) t (q :: qs) (r :: ans)

private theorem invoke_step {s f r b q} (step : Step s f r b) (ok : f.decode = some q)
    (yes : KTrace.admit (s q.owner) q = true) :
    r = answer q ∧ b = KTrace.update s q ⟨(s q.owner).epoch + 1, (s q.owner).fuel - q.code.length⟩ := by
  obtain ⟨e, lt, c, size, fuel⟩ := of_decide_eq_true yes
  apply Prod.mk.inj
  rw [step.valid ok]
  unfold KTrace.update
  simp [applyOne, dispatch, e, Nat.not_le_of_lt lt, c, Nat.not_lt_of_ge size,
    Nat.not_lt_of_ge fuel, answer]

theorem extract {s fs rs t} (h : KServiceSession.Run s fs rs t) :
    ∃ qs, Filter s fs rs t qs (qs.map answer) := by
  induction h with
  | nil => exact ⟨[], .nil _⟩
  | @cons s f r b fs rs t step _ ih =>
    obtain ⟨qs, rest⟩ := ih
    cases ok : f.decode with
    | none =>
      obtain ⟨rfl, rfl⟩ := step.malformed_unchanged ok
      exact ⟨qs, .malformed ok rest⟩
    | some q =>
      cases admit : KTrace.admit (s q.owner) q with
      | false => exact ⟨qs, .denied ok admit step rest⟩
      | true =>
        obtain ⟨rfl, _⟩ := invoke_step step ok admit
        exact ⟨q :: qs, .invoke ok admit step rest⟩

variable {s fs rs t qs ans}

theorem Filter.run (h : Filter s fs rs t qs ans) : KServiceSession.Run s fs rs t := by
  induction h with
  | nil => exact .nil _
  | malformed bad _ ih => exact .cons (.malformed bad) ih
  | denied _ _ step _ ih | invoke _ _ step _ ih => exact .cons step ih

theorem Filter.answers (h : Filter s fs rs t qs ans) : ans = qs.map answer := by
  induction h with
  | nil => rfl
  | malformed _ _ ih | denied _ _ _ _ ih => exact ih
  | invoke ok yes step _ ih => rw [List.map_cons, (invoke_step step ok yes).1, ih]

theorem Filter.small (h : Filter s fs rs t qs ans) : ∀ q ∈ qs, q.code.length ≤ 256 := by
  induction h with
  | nil => simp
  | malformed _ _ ih | denied _ _ _ _ ih => exact ih
  | invoke ok _ _ _ ih => exact List.forall_mem_cons.mpr ⟨(Frame.bounds ok).2.1.2, ih⟩

theorem Filter.length (h : Filter s fs rs t qs ans) : qs.length ≤ fs.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | malformed _ _ ih | denied _ _ _ _ ih => exact Nat.le_succ_of_le ih
  | invoke _ _ _ _ ih => exact Nat.succ_le_succ ih

/-- Invalid bytecode still ran. Rejections and cancellations did not. -/
def invoked : Response → Bool
  | .invalid | .result _ => true
  | .rejected | .cancelled => false

private theorem denied_dispatch {a q} (no : KTrace.admit a q = false) :
    let out := dispatch KInvoke.engine a q
    invoked out.1 = false ∧ out.2.fuel = a.fuel := by
  unfold dispatch
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  next ticket cancel budget =>
    simp only [not_or, ne_eq, Decidable.not_not, ge_iff_le, Nat.not_le, Bool.not_eq_true,
      gt_iff_lt, Nat.not_lt] at ticket cancel budget
    exact False.elim (of_decide_eq_false no ⟨ticket.1, ticket.2, cancel, budget⟩)

private theorem denied_step {s f r b q} (step : Step s f r b) (ok : f.decode = some q)
    (no : KTrace.admit (s q.owner) q = false) :
    invoked r = false ∧ ∀ i, (b i).fuel = (s i).fuel := by
  have eq := step.valid ok
  simp only [applyOne, Prod.mk.injEq] at eq
  rw [eq.1, eq.2]
  obtain ⟨denied, fuel⟩ := denied_dispatch no
  refine ⟨denied, fun i => ?_⟩
  by_cases e : i = q.owner <;> simp [e, fuel]

/-- Only invocations consume fuel, including those returning `invalid`. -/
theorem Filter.fuel (h : Filter s fs rs t qs ans) (i : Nat) :
    (t i).fuel + ((qs.filter fun q => i == q.owner).map fun q => q.code.length).sum = (s i).fuel := by
  induction h with
  | nil => rfl
  | malformed _ _ ih => exact ih
  | denied ok no step _ ih => exact ih.trans ((denied_step step ok no).2 i)
  | @invoke s _ q _ _ _ _ _ _ _ ok yes step _ ih =>
    rw [(invoke_step step ok yes).2] at ih
    by_cases e : i = q.owner
    · subst i
      have enough := (of_decide_eq_true yes).2.2.2.2
      simp only [KTrace.update, ↓reduceIte] at ih
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · simpa [KTrace.update, e] using ih

private theorem invoked_answer (q : Request) : invoked (answer q) = true := by
  unfold answer
  cases KInvoke.engine q.input q.code <;> rfl

/-- Filtering by receipt status recovers the exact ordered pairs. The original
frames, including owner and packet bytes, are the canonical request encodings. -/
theorem Filter.projection (h : Filter s fs rs t qs ans) :
    let selected := (fs.zip (rs.map Prod.snd)).filter fun p => invoked p.2
    selected = (qs.map frame).zip ans ∧ selected.filterMap (fun p => p.1.decode) = qs := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | malformed _ _ ih => exact ih
  | denied ok no step _ ih =>
    simpa only [List.map_cons, List.zip_cons_cons, List.filter_cons, (denied_step step ok no).1,
      Bool.false_eq_true, ↓reduceIte] using ih
  | @invoke _ f q _ _ _ _ _ _ _ ok yes step _ ih =>
    have same : frame q = f := by
      obtain ⟨owner, _, packet⟩ := Wire.decode_iff.mp ok
      rw [frame, owner, packet]
    have called := (invoke_step step ok yes).1
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, called, invoked_answer,
      ↓reduceIte, List.filterMap_cons, ok, same, List.cons.injEq, true_and]
    exact ih

open Sys.KServiceMailbox

/-- Specialize the projection to the mailbox's actual log, not a witness log. -/
theorem Filter.committed {d es}
    (h : Filter s (committedFrames d es) (committedReceipts d es) t qs ans) :
    (KServiceMailbox.committed d es).filter (fun p => invoked p.2) = (qs.map frame).zip ans := by
  have eq : KServiceMailbox.committed d es =
      (committedFrames d es).zip ((committedReceipts d es).map Prod.snd) :=
    List.zip_of_prod rfl (by rw [committedReceipts, List.map_map]; rfl)
  rw [eq]
  exact h.projection.1

private theorem session_unique {rs' t'} (a : KServiceSession.Run s fs rs t)
    (b : KServiceSession.Run s fs rs' t') : rs = rs' ∧ t = t' := by
  induction a generalizing rs' t' with
  | nil => cases b; exact ⟨rfl, rfl⟩
  | cons step _ ih =>
    cases b with
    | cons step' rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (step.refines.trans step'.refines.symm)
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

/-- Initial accounts and input frames determine both output streams and the final bank. -/
theorem Filter.unique {rs' t' qs' ans'} (a : Filter s fs rs t qs ans)
    (b : Filter s fs rs' t' qs' ans') : rs = rs' ∧ t = t' ∧ qs = qs' ∧ ans = ans' := by
  obtain ⟨rfl, rfl⟩ := session_unique a.run b.run
  have same := a.projection.2.symm.trans b.projection.2
  exact ⟨rfl, rfl, same, by rw [a.answers, b.answers, same]⟩

#print axioms extract
#print axioms Filter.small
#print axioms Filter.length
#print axioms Filter.fuel
#print axioms Filter.committed
#print axioms Filter.unique

end FormLang.Architecture.ServicePilotMailAdmission
