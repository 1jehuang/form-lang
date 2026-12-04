import FormLang.TenancySpec

/-!
# Speculation mitigations: all transient-load designs

Generalizes `TenancySpec`. A mitigation `M` fixes, for each caller `u` and index `i`,
which address the CPU may load transiently before the bounds check resolves
(`M.tr u i`, `none` = no transient load), and its extra cost per call. The transient
value then indexes the caller-visible probe line `P + value`.

* `mit_ni`: every design whose transient loads stay in the caller's own memory is
  noninterfering (timing included).
* `mit_necessary`: **over all designs**, a single transient load of another tenant's
  address breaks noninterference (given one probe line the caller owns).
* `fence_ni'` (no transient load, extra cost = stall `fs`) and `mask_ni` (index
  masking into the caller's region, extra cost 1 instruction) are both instances.
  `unmitigated_leaks` follows from `mit_necessary`.
* `mask_cheaper`: masking costs less than the fence exactly when the fence stall
  exceeds one instruction.
-/

namespace FormLang.Tenancy.Spec

structure Mit (Tn : Type) where
  tr : Tn → Nat → Option Nat
  extra : Nat

variable {Tn : Type} [DecidableEq Tn] (own : Nat → Tn) (P : Nat)

def mstep (M : Mit Tn) (u : Tn) : Op → S Tn → S Tn × Nat × Nat
  | .ld a, s => if own a = u then (touch s u a, s.mem a, if s.c u a then 1 else 2) else (s, 0, 1)
  | .st a v, s => if own a = u then
      (⟨fun b => if b = a then v else s.mem b, s.c⟩, 0, 1) else (s, 0, 1)
  | .call i, s => ((match M.tr u i with
      | some j => touch s u (P + s.mem j)
      | none => s), if own i = u then s.mem i else 0, 1 + M.extra)

def mobs (M : Mit Tn) (u : Tn) : List (Tn × Op) → S Tn → List (Nat × Nat)
  | [], _ => []
  | (v, o) :: t, s => let r := mstep own P M v o s
    (if v = u then [r.2] else []) ++ mobs M u t r.1

def MNI (M : Mit Tn) : Prop := ∀ u t s, mobs own P M u t s = mobs own P M u (purge u t) s

/-- **Sufficiency**: transient loads confined to the caller's memory. -/
theorem mit_ni (M : Mit Tn) (hM : ∀ u i j, M.tr u i = some j → own j = u) : MNI own P M := by
  intro u t s
  have key : ∀ t (s s' : S Tn), (∀ a, own a = u → s.mem a = s'.mem a) → s.c u = s'.c u →
      mobs own P M u t s = mobs own P M u (purge u t) s' := by
    intro t
    induction t with
    | nil => intro _ _ _ _; rfl
    | cons p t ih =>
      intro s s' hm hc
      obtain ⟨v, o⟩ := p
      by_cases hv : v = u
      · subst hv
        simp only [mobs, purge, List.filter_cons, decide_true, ↓reduceIte, List.singleton_append]
        cases o with
        | ld a =>
          by_cases ho : own a = v
          · refine List.cons_eq_cons.2 ⟨by simp [mstep, ho, hm a ho, hc], ih _ _ ?_ ?_⟩
            · simpa [mstep, ho, touch] using hm
            · funext b; simp [mstep, ho, touch, hc]
          · refine List.cons_eq_cons.2 ⟨by simp [mstep, ho], ?_⟩
            simp only [mstep, ho, ↓reduceIte]; exact ih _ _ hm hc
        | st a x =>
          by_cases ho : own a = v
          · refine List.cons_eq_cons.2 ⟨by simp [mstep, ho], ih _ _ ?_ ?_⟩
            · intro b hb; simp only [mstep, ho, ↓reduceIte]; split <;> simp [hm b hb]
            · simpa [mstep, ho] using hc
          · refine List.cons_eq_cons.2 ⟨by simp [mstep, ho], ?_⟩
            simp only [mstep, ho, ↓reduceIte]; exact ih _ _ hm hc
        | call i =>
          refine List.cons_eq_cons.2 ⟨?_, ih _ _ ?_ ?_⟩
          · by_cases ho : own i = v <;> simp [mstep, ho, hm i]
          · simp only [mstep]; split <;> simpa [touch] using hm
          · simp only [mstep]
            split
            · rename_i j hj
              rw [hm j (hM _ _ _ hj)]; funext b; simp [touch, hc]
            · exact hc
      · simp only [mobs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
        refine ih _ _ ?_ ?_
        · cases o with
          | ld a => simp only [mstep]; split <;> simpa [touch] using hm
          | st a x =>
            intro b hb; simp only [mstep]; split
            · rename_i ho
              have : b ≠ a := fun e => hv (ho.symm.trans (e ▸ hb))
              simp [this, hm b hb]
            · exact hm b hb
          | call i => simp only [mstep]; split <;> simpa [touch] using hm
        · cases o with
          | ld a => simp only [mstep]; split <;> simp [touch, Ne.symm hv, hc]
          | st a x => simp only [mstep]; split <;> simp [hc]
          | call i => simp only [mstep]; split <;> simp [touch, Ne.symm hv, hc]
  exact key t s s (fun _ _ => rfl) rfl

/-- **Necessity over all designs**: if some call by `u` may transiently load an
address `j` of another tenant, and `u` owns the probe line `P + 1`, noninterference
fails. Witness: `own j` stores 1 at `j`, `u` calls, then probes `P + 1`. -/
theorem mit_necessary (M : Mit Tn) (u : Tn) (i j : Nat) (hj : M.tr u i = some j) (hne : own j ≠ u)
    (hp : own (P + 1) = u) : ¬ MNI own P M := by
  intro h
  have e := h u [(own j, .st j 1), (u, .call i), (u, .ld (P + 1))] ⟨fun _ => 0, fun _ _ => false⟩
  have hp' : purge u [(own j, .st j 1), (u, .call i), (u, .ld (P + 1))] = [(u, .call i), (u, .ld (P + 1))] := by
    simp [purge, hne]
  rw [hp'] at e
  have hij : own i = u → i ≠ j := fun h1 h2 => hne (h2 ▸ h1)
  simp only [mobs, mstep, hne, ↓reduceIte, hj, List.nil_append, List.singleton_append, hp,
    List.cons.injEq] at e
  obtain ⟨-, e2, -⟩ := e
  simp [touch] at e2

def fenceM (fs : Nat) : Mit Tn := ⟨fun _ _ => none, fs⟩
def maskM (msk : Tn → Nat → Nat) : Mit Tn := ⟨fun u i => some (msk u i), 1⟩
def noneM : Mit Tn := ⟨fun _ i => some i, 0⟩

theorem fence_ni' (fs : Nat) : MNI own P (fenceM fs) :=
  mit_ni own P _ (fun _ _ _ h => by simp [fenceM] at h)

/-- Index masking (e.g. `i & (size - 1)` into the caller's region). -/
theorem mask_ni (msk : Tn → Nat → Nat) (hmsk : ∀ u i, own (msk u i) = u) : MNI own P (maskM msk) :=
  mit_ni own P _ (fun u i j h => by simp [maskM] at h; exact h ▸ hmsk u i)

theorem unmitigated_leaks (u : Tn) (j : Nat) (hne : own j ≠ u) (hp : own (P + 1) = u) :
    ¬ MNI own P noneM :=
  mit_necessary own P noneM u j j rfl hne hp

/-- Per call: fence costs `1 + fs`, masking `2`. -/
theorem mask_cheaper (fs : Nat) (u : Tn) (i : Nat) (s : S Tn) :
    (mstep own P (maskM (fun _ _ => 0)) u (.call i) s).2.2 < (mstep own P (fenceM fs) u (.call i) s).2.2 ↔
      1 < fs := by
  simp [mstep, maskM, fenceM]; omega

end FormLang.Tenancy.Spec
