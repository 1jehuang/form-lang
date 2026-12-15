import FormLang.Stage2.TermKernelGuards

/-!
The guest memo key does not include remaining fuel. At the term level this
is justified for *completed* rewrites: two successful depths cannot return
different values. This result says nothing about a concrete slot, pointer,
resource use, or the existence of a successful depth for arbitrary syntax.
-/
namespace FormLang.Stage2.TermKernel

variable {k l : Nat}

namespace Term

variable {f t x r u : Term} {cut : Nat}

private theorem apply_mono_of_rewrite
    (sub : ∀ {x t r : Term}, rewrite k x 0 t = some r → rewrite l x 0 t = some r)
    (ok : applyNF k f x = some r) : applyNF l f x = some r := by
  cases f with
  | lam a b => exact sub (t := b) (x := x) ok
  | sort | var | pi | app => exact ok

/-- Even untyped inputs have stable results whenever rewriting succeeds. -/
theorem rewrite_mono (le : k ≤ l) (ok : rewrite k x cut t = some r) :
    rewrite l x cut t = some r := by
  induction k generalizing l t x cut r with
  | zero => contradiction
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have smaller := Nat.le_of_succ_le_succ le
      rw [rewrite.eq_def] at ok ⊢
      dsimp only at ok ⊢
      by_cases skip : t.free ≤ cut
      · simpa only [ite_eq_left skip] using ok
      simp only [ite_eq_right skip] at ok ⊢
      cases t with
      | sort | var => exact ok
      | pi a b | lam a b =>
        obtain ⟨v,left,rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨w,right,result⟩ := Option.bind_eq_some_iff.mp rest
        exact Option.bind_eq_some_iff.mpr ⟨v, ih smaller left,
          Option.bind_eq_some_iff.mpr ⟨w, ih smaller right, result⟩⟩
      | app f y =>
        obtain ⟨v,left,rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨w,right,result⟩ := Option.bind_eq_some_iff.mp rest
        have rebuilt : applyNF l v w = some r :=
          apply_mono_of_rewrite (k := k) (fun h => ih smaller h) result
        exact Option.bind_eq_some_iff.mpr ⟨v, ih smaller left,
          Option.bind_eq_some_iff.mpr ⟨w, ih smaller right, rebuilt⟩⟩

theorem rewrite_unique (left : rewrite k x cut t = some r)
    (right : rewrite l x cut t = some u) : r = u := by
  rcases Nat.le_total k l with le | le
  · exact Option.some.inj ((rewrite_mono le left).symm.trans right)
  · exact Option.some.inj (left.symm.trans (rewrite_mono le right))

theorem applyNF_mono (le : k ≤ l) (ok : applyNF k f x = some r) :
    applyNF l f x = some r := apply_mono_of_rewrite (fun h => rewrite_mono le h) ok

end Term

variable {s t : State} {op arg : Nat}

private theorem apply_mono (le : k ≤ l) (ok : s.apply k = some t) : s.apply l = some t := by
  unfold State.apply at ok ⊢
  split at ok <;> try contradiction
  rename_i x ty f a b rest stack
  split at ok <;> try contradiction
  rename_i same
  obtain ⟨r, app, restOK⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c, sub, eq⟩ := Option.bind_eq_some_iff.mp restOK
  rw [ite_eq_left same]
  exact Option.bind_eq_some_iff.mpr ⟨r, Term.applyNF_mono le app,
    Option.bind_eq_some_iff.mpr ⟨c, Term.rewrite_mono le sub, eq⟩⟩

theorem step_mono (le : k ≤ l) (ok : step k s op arg = some t) : step l s op arg = some t := by
  obtain ⟨cap, action⟩ := step_iff.mp ok
  refine step_iff.mpr ⟨cap, ?_⟩
  unfold dispatch at action
  split at action <;> first | exact action | contradiction | exact apply_mono le action

theorem run_mono {s : State} {actions : List Nat} (le : k ≤ l)
    (ok : run k s actions = .ok t) : run l s actions = .ok t := by
  match actions with
  | [] => exact ok
  | [_] => contradiction
  | op :: arg :: rest =>
    rw [run] at ok ⊢
    split at ok <;> try contradiction
    rename_i mid action
    rw [step_mono le action]
    exact run_mono (actions := rest) (s := mid) le ok
termination_by structural actions

/-- Changing the action limit and depth bound from the small profile to the
hosted profile preserves the entire returned table, not just its length. -/
theorem hosted_of_small {words : List Nat} {ds : List Decl}
    (ok : verifyWith .small words = .ok ds) : verify words = .ok ds := by
  cases words with
  | nil => contradiction
  | cons count actions =>
    obtain ⟨cap, size, ran, pos⟩ := verifyWith_ok_iff.mp ok
    exact verifyWith_ok_iff.mpr ⟨Nat.le_trans cap (by decide), size,
      run_mono (by decide) ran, pos⟩

end FormLang.Stage2.TermKernel
