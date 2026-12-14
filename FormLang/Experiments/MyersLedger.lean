import FormLang.BoundLedger
import FormLang.Experiments.MyersHamming
import FormLang.Levenshtein.Schedule

/-! A model-level audit, not an x86 cost model. Nine 750-byte inputs, one
fresh table per request. An operation chooses a common corridor radius for
all pairs. Its tariff is the number of vector block-steps in nine logical
four-lane sweeps, with no charge for setup, guards, storage or output. -/
namespace FormLang.MyersLedger
open BoundLedger MyersUnary MyersCorridor

abbrev Word := {w : List UInt8 // w.length = 750}
structure State where
  input : Fin 9 → Word
  table : Fin 9 → Fin 9 → Nat
  epoch : Nat

def spec (s t : State) : Prop :=
  t.epoch > s.epoch ∧ t.input = s.input ∧
  ∀ i j, i < j → t.table i j = distance (s.input i).val (s.input j).val

def width (r b : Nat) := min 750 (64*b + 64 + r) - (64*b - r)
def work (r : Nat) := 9 * ((List.range 12).map (width r)).sum

def compute (r : Nat) (s : State) : State :=
  { s with
    epoch := s.epoch + 1
    table := fun i j =>
      restricted (tile r (fun k => k/64*64) (fun _ => 64))
        (s.input i).val.reverse (s.input j).val.reverse }

abbrev iface : Iface Unit where
  Op := Nat
  St := State
  step r s := (compute r s, ⟨fun _ => work r⟩)

def floorAt (r : Nat) : Budget iface := fun _ => ⟨fun _ => work r⟩

theorem safe (r : Nat) (hr : 375 ≤ r) : Meets iface spec (.op r) := by
  intro s
  refine ⟨Nat.lt_succ_self _, rfl, ?_⟩
  intro i j _
  have hi := (s.input i).property
  have hj := (s.input j).property
  have same := hi.trans hj.symm
  apply MyersHamming.driver_grid_exact _ _ same
  suffices ∀ a b, MyersHamming.substitutions a b ≤ a.length by
    exact Nat.le_trans (this _ _) (by omega)
  intro a
  induction a with
  | nil => simp [MyersHamming.substitutions]
  | cons x xs ih =>
    intro b
    cases b with
    | nil => simp [MyersHamming.substitutions]
    | cons y ys =>
      have := ih ys
      rw [MyersHamming.substitutions, List.length_cons]
      split <;> omega

private theorem monoSum {a b : Nat} (h : a ≤ b) (bs : List Nat) :
    (bs.map (width a)).sum ≤ (bs.map (width b)).sum := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    unfold width
    apply Nat.le_trans (Nat.sub_le_sub_right _ _)
    · exact Nat.sub_le_sub_left (Nat.sub_le_sub_left h _) _
    · exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left h _)⟩

theorem monotone {a b : Nat} (h : a ≤ b) : work a ≤ work b :=
  Nat.mul_le_mul_left _ (monoSum h _)

/-- A syntactic restriction on possible op radii, not on the price itself. -/
def radii (lo : Nat) : Program iface → Prop
  | .op r => lo ≤ r
  | .skip => True
  | .seq p q | .ite _ p q => radii lo p ∧ radii lo q
  | .rep _ p => radii lo p

def rule (lo : Nat) : Rule iface := ⟨s!"Every sweep radius ≥ {lo}", radii lo⟩

private theorem unrestricted (p : Program iface) : radii 0 p := by
  induction p with
  | op r => exact Nat.zero_le r
  | skip => trivial
  | seq _ _ a b | ite _ _ _ a b => exact ⟨a,b⟩
  | rep _ _ a => exact a

private theorem progress (r : Nat) (p : Program iface) (h : radii r p) (s : State) :
    post iface p s = s ∨ work r ≤ (cost iface p s).get () := by
  induction p generalizing s with
  | op a => exact .inr (monotone h)
  | skip => exact .inl rfl
  | ite c p q a b =>
    cases hc : c s
    · simpa only [post, cost, exec, hc, Bool.false_eq_true, ↓reduceIte] using b h.2 s
    · simpa only [post, cost, exec, hc, ↓reduceIte] using a h.1 s
  | seq p q a b =>
    rw [post_seq, cost_seq, Cost.add_get]
    rcases a h.1 s with same | le
    · rw [same]
      exact (b h.2 s).imp_right (fun v => by omega)
    · exact .inr (by omega)
  | rep n p a =>
    induction n generalizing s with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [cost_rep_succ, Cost.add_get]
      change post iface (.rep n p) (post iface p s) = s ∨ _
      rcases a h s with same | le
      · rw [same]
        exact (ih h s).imp_right (fun v => by omega)
      · exact .inr (by omega)

theorem radius_bound (r : Nat) : Bound (I := iface) spec [rule r] (floorAt r) := by
  intro p ok allowed s resource
  cases resource
  rcases progress r p (allowed (rule r) (by simp)) s with same | le
  · have impossible := (ok s).1
    rw [same] at impossible
    exact False.elim (Nat.lt_irrefl _ impossible)
  · exact le

theorem base : Bound (I := iface) spec [] (floorAt 0) :=
  (radius_bound 0).drop (rule 0) fun q _ _ => unrestricted q


/-- Removing the radius guard changes the floor. A matching lower and
    upper bound under one guard gives no license to retain the same floor. -/
def trial (r lo : Nat) (ok : Meets iface spec (.op r)) (h : lo ≤ r) :
    Bracket (I := iface) spec [rule lo] where
  incumbent := .op r
  correct := ok
  admitted := by
    intro a mem
    rw [List.mem_singleton.mp mem]
    exact h
  floor := floorAt lo
  valid := radius_bound lo

theorem restricted_optimal (r : Nat) (h : 375 ≤ r) :
    OptimalIn iface (Allowed [rule r]) spec (.op r) := by
  apply (trial r r (safe r h) (Nat.le_refl _)).zero
  intro s
  apply Cost.ext
  funext u
  exact Nat.sub_self (work r)

/-- The cheaper program is correct for *every* input of the same shape,
    not just the file in the benchmark. -/
theorem escaped (r lo : Nat) (ok : Meets iface spec (.op r)) (cheap : work r < work lo) :
    ¬ LowerBound iface spec (floorAt lo) := by
  intro h
  let w : Word := ⟨List.replicate 750 0, List.length_replicate⟩
  exact Nat.not_lt_of_ge (h _ ok ⟨fun _ => w, fun _ _ => 0, 0⟩ ()) cheap

theorem no_full_transfer : ¬ LowerBound iface spec (floorAt 704) :=
  escaped 375 704 (safe 375 (by decide)) (by decide)

theorem false_obligation : ¬ ((radius_bound 704).claim.ledger.Holds) :=
  fun holds => no_full_transfer ((radius_bound 704).claim.proof holds)

/-- This finite ledger is minimal for the old floor: the weaker guard is
    dispensable, yet the stronger one cannot be removed even if we keep it. -/
def reducedFull : Reduced (I := iface) spec (floorAt 704) [rule 375, rule 704] where
  rules := [rule 704]
  subset := fun a ha => List.mem_cons_of_mem _ ha
  valid := radius_bound 704
  essential := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    let w : Word := ⟨List.replicate 750 0, List.length_replicate⟩
    refine ⟨.op 375, safe 375 (by decide), ?_, ⟨fun _ => w, fun _ _ => 0, 0⟩, (), ?_⟩
    · intro b hb ne
      exact False.elim (ne (List.mem_singleton.mp hb))
    · change work 375 < work 704
      decide

/-- A second escape: when the full score is 750, substitutions suffice.
    Otherwise 749 is already an upper bound, so radius 374 suffices. -/
theorem diagonal_kept (r : Nat) (a b : List UInt8) (h : a.length = b.length) :
    restricted (tile r (fun i => i/64*64) (fun _ => 64)) a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [restricted, ← h]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have len : xs.length = ys.length := by simpa using h
      have keep : tile r (fun i => i/64*64) (fun _ => 64) xs.length ys.length = true := by
        simp only [tile, decide_eq_true_eq]; omega
      rw [restricted, keep, List.length_cons]
      simp only [ite_true]
      apply Nat.le_trans (Nat.min_le_right _ _)
      have := ih ys len
      split <;> omega

theorem narrower : Meets iface spec (.op 374) := by
  intro s
  refine ⟨Nat.lt_succ_self _, rfl, ?_⟩
  intro i j _
  let a := (s.input i).val
  let b := (s.input j).val
  have ha : a.length = 750 := (s.input i).property
  have hb : b.length = 750 := (s.input j).property
  have len : a.reverse.length = b.reverse.length := by simp [ha,hb]
  let mask := tile 374 (fun i => i/64*64) (fun _ => 64)
  change restricted mask a.reverse b.reverse = distance a b
  rw [← MyersHamming.reverse_distance a b (ha.trans hb.symm)]
  have n : a.reverse.length = 750 := by simp [ha]
  by_cases cheap : distance a.reverse b.reverse ≤ 749
  · apply preserve (r := 374) _ _ _ (by omega) (by omega)
    intro u v first second
    simp only [mask, tile, decide_eq_true_eq]; omega
  · exact Nat.le_antisymm (Nat.le_trans (diagonal_kept 374 _ _ len) (by omega))
      (MyersCorridor.lower _ _ _)

theorem no_half_transfer : ¬ LowerBound iface spec (floorAt 375) :=
  escaped 374 375 narrower (by decide)

/-- A genuine same-scope sequence: no extra guard, no change of objective. -/
def openTrial (r : Nat) (ok : Meets iface spec (.op r)) : Bracket (I := iface) spec [] where
  incumbent := .op r
  correct := ok
  admitted := fun _ h => nomatch h
  floor := floorAt 0
  valid := base

theorem progress_gap (s : State) :
    (openTrial 374 narrower).gap s ≤ (openTrial 375 (safe 375 (by decide))).gap s :=
  Bracket.narrows (openTrial 375 (safe 375 (by decide))) (openTrial 374 narrower)
    (fun _ _ => monotone (show 374 ≤ 375 by decide)) (fun _ => Cost.le_refl _) s


/-- The witness invalidates this floor with no restrictions. So if just one
    remains, it must be indispensable regardless of its name or implementation. -/
def lastRule : Resolver (I := iface) spec (floorAt 704) := fun _ rest _ =>
  match rest with
  | [] => some (.keep (by
      let w : Word := ⟨List.replicate 750 0, List.length_replicate⟩
      refine ⟨.op 375, safe 375 (by decide), ?_, ⟨fun _ => w, fun _ _ => 0, 0⟩, (), ?_⟩
      · intro b hb ne
        exact False.elim (ne (List.mem_singleton.mp hb))
      · change work 375 < work 704
        decide))
  | _ :: _ => none

/- In contrast, no choice of schedule needs to be assumed to prove the
    fresh-table lower bound. Let the minimizer remove both test restrictions. -/
namespace Materialize
open Levenshtein.Schedule

def guesses : List (Rule Levenshtein.Schedule.iface) :=
  [⟨"Use exactly our schedule", fun q => q = body⟩,
   ⟨"Emit at most 36 pair results", fun q => ∀ s,
     (cost Levenshtein.Schedule.iface q s).get .queries ≤ 36⟩]

theorem anyRules (rs : List (Rule Levenshtein.Schedule.iface)) :
    Bound (I := Levenshtein.Schedule.iface) Levenshtein.Schedule.spec rs exactCost :=
  fun q ok _ => lower_bound q ok

def audit := minimize (anyRules guesses) (fun _ rest _ => some (.drop (anyRules rest)))

theorem empty : audit.map (fun c => c.rules.length) = some 0 := by rfl

theorem exact : Optimal Levenshtein.Schedule.iface Levenshtein.Schedule.spec body :=
  schedule.optimal

end Materialize

/-- Exactly the radii which include every column in every block, not an
    arbitrarily stronger convenient hypothesis. -/
theorem full_iff (r : Nat) : (∀ b < 12, width r b = 750) ↔ 704 ≤ r := by
  constructor
  · intro h
    have last := h 11 (by decide)
    unfold width at last
    omega
  · intro h b hb
    unfold width
    omega

/-- Dropping the 704 guard breaks the stated floor even if the weaker
    375 guard is retained. This is not just a failure of proof search. -/
theorem weaker_insufficient : ¬ Bound (I := iface) spec [rule 375] (floorAt 704) := by
  intro h
  let w : Word := ⟨List.replicate 750 0, List.length_replicate⟩
  have le := h _ (safe 375 (by decide)) (trial 375 375 (safe 375 (by decide)) (by decide)).admitted
    ⟨fun _ => w, fun _ _ => 0, 0⟩ ()
  exact Nat.not_lt_of_ge le (show work 375 < work 704 by decide)

private theorem both : Bound (I := iface) spec [rule 375, rule 704] (floorAt 704) :=
  (radius_bound 704).relax fun _ _ allowed a ha => allowed a (List.mem_cons_of_mem _ ha)

example : both.audit = [((rule 375).name, .unresolved), ((rule 704).name, .unresolved)] := by
  rfl

/-- Classify by the remaining predicate, never by its display name. Predicate
    equality is classical here, so this is a proof regression, not a search procedure. -/
private noncomputable def reviewFull : Reviewer (I := iface) spec (floorAt 704) := by
  classical
  intro a rest _
  exact if h : rest = [rule 704] then .unnecessary (h.symm ▸ radius_bound 704)
    else if h : rest = [rule 375] then .necessary (by
      subst rest
      let w : Word := ⟨List.replicate 750 0, List.length_replicate⟩
      refine ⟨.op 375, safe 375 (by decide), ?_, ⟨fun _ => w, fun _ _ => 0, 0⟩, (), ?_⟩
      · exact (trial 375 375 (safe 375 (by decide)) (by decide)).admitted
      · change work 375 < work 704
        decide)
    else .unresolved

example : both.audit reviewFull =
    [((rule 375).name, .unnecessary), ((rule 704).name, .necessary)] := by
  have diff : [rule 375] ≠ [rule 704] := by
    intro eq
    exact absurd (congrArg Rule.name (List.cons.inj eq).1) (by decide)
  have swapped : Bound (I := iface) spec [rule 704, rule 375] (floorAt 704) :=
    (radius_bound 704).relax fun _ _ allowed a ha => by
      rw [List.mem_singleton.mp ha]
      exact allowed _ (List.mem_cons_self ..)
  change [((rule 375).name, (reviewFull _ _ both).status),
          ((rule 704).name, (reviewFull _ _ swapped).status)] = _
  simp [reviewFull, diff, Review.status]

def keepAudit := minimize (radius_bound 704) lastRule

theorem keep_result : keepAudit.map (fun c => c.rules.length) = some 1 := by rfl

theorem unknown_result : minimize (radius_bound 375) (fun _ _ _ => none) = none := by rfl

/-- A cheap special case disproves any larger **constant pointwise** floor
    in this model. This does not make radius zero correct on every input. -/
private theorem equal_score (a : List UInt8) :
    restricted (tile 0 (fun i => i/64*64) (fun _ => 64)) a a = 0 ∧ distance a a = 0 := by
  induction a with
  | nil => simp [restricted, distance]
  | cons x xs ih =>
    have keep : tile 0 (fun i => i/64*64) (fun _ => 64) xs.length xs.length = true := by
      simp only [tile, decide_eq_true_eq]; omega
    rw [restricted, distance, keep, ih.1, ih.2]
    simp

def allEqual (s : State) : Bool :=
  (List.finRange 9).all fun i => (s.input i).val == (s.input 0).val

def adaptive : Program iface := .ite allEqual (.op 0) (.op 374)

theorem adaptive_correct : Meets iface spec adaptive := by
  intro s
  by_cases h : allEqual s = true
  · change spec s (exec iface.step (.ite allEqual (.op 0) (.op 374)) s).1
    rw [exec, ite_eq_left h]
    refine ⟨Nat.lt_succ_self _, rfl, ?_⟩
    intro i j _
    have same (u : Fin 9) : (s.input u).val = (s.input 0).val :=
      eq_of_beq (List.all_eq_true.mp h u (by simp))
    change restricted _ (s.input i).val.reverse (s.input j).val.reverse = _
    rw [same i, same j, (equal_score _).1, (equal_score _).2]
  · simpa only [post, adaptive, exec, h, Bool.false_eq_true, ↓reduceIte] using narrower s

theorem adaptive_price (s : State) (yes : allEqual s = true) :
    (cost iface adaptive s).get () = work 0 := by
  change (exec iface.step adaptive s).2.get () = _
  rw [adaptive, exec, ite_eq_left yes]
  rfl

theorem uniform_ceiling (b : Nat)
    (bound : LowerBound iface spec (fun _ => ⟨fun _ => b⟩)) : b ≤ work 0 := by
  let w : Word := ⟨List.replicate 750 0, List.length_replicate⟩
  let s : State := ⟨fun _ => w, fun _ _ => 0, 0⟩
  have yes : allEqual s = true := by simp [allEqual, s]
  exact Nat.le_trans (bound adaptive adaptive_correct s ()) (Nat.le_of_eq (adaptive_price s yes))

/-- No extra guard can be silently identified with the input contract. -/
theorem blocked (r : Nat) (cheaper : work 0 < work r) :
    ¬ (radius_bound r).claim.ledger.Holds := by
  intro h
  exact Nat.not_lt_of_ge (uniform_ceiling (work r) ((radius_bound r).claim.proof h)) cheaper

/-- The sharp constant floor still leaves a large gap on nonuniform data.
    This is an upper bound on *possible* savings, not an attainable speedup. -/
theorem upper_savings (q : Program iface) (ok : Meets iface spec q) (s : State) :
    work 374 ≤ (cost iface q s).get () + (work 374 - work 0) :=
  (openTrial 374 narrower).savings q ok (fun _ h => nomatch h) s ()

end FormLang.MyersLedger
