import FormLang.Experiments.Utf8Spec

namespace FormLang.Utf8.Reads

/-- Deterministic adaptive byte queries. Length is free, computation between
queries unrestricted. Repeats and out-of-bounds queries are allowed. -/
inductive Tree where
  | done (answer : Bool)
  | ask (index : Nat) (next : Option UInt8 → Tree)

def run (xs : List UInt8) : Tree → Bool × List Nat
  | .done b => (b, [])
  | .ask i k => let r := run xs (k xs[i]?); (r.1, i :: r.2)

def Correct (n : Nat) (t : Tree) : Prop :=
  ∀ xs : List UInt8, xs.length = n → ((run xs t).1 = true ↔ Valid xs)

theorem skipped (xs : List UInt8) (i : Nat) (b : UInt8) (t : Tree)
    (h : i ∉ (run xs t).2) : run (xs.set i b) t = run xs t := by
  induction t with
  | done => rfl
  | ask j k ih =>
    simp only [run, List.mem_cons, not_or] at h
    simp only [run, List.getElem?_set_ne h.1, ih _ h.2]

private theorem noFF {xs : List UInt8} {p q r : Nat} (h : Scan p q r xs) :
    (255 : UInt8) ∉ xs := by
  induction xs generalizing p q r with
  | nil => simp
  | cons x xs ih =>
    rw [Scan] at h
    simp only [List.mem_cons, not_or]
    refine ⟨?_, ih h.2.2.2⟩
    rintro rfl
    exact (by decide : ¬ ((255 : UInt8).toNat < 192 ∨
      194 ≤ (255 : UInt8).toNat ∧ (255 : UInt8).toNat ≤ 244)) h.1

/-- Every in-bounds address occurs, not just a total of n probes. -/
theorem covers {xs : List UInt8} {t : Tree} (ok : Correct xs.length t) (v : Valid xs) :
    List.range xs.length ⊆ (run xs t).2 := by
  intro i hi
  apply Classical.byContradiction
  intro miss
  have a := (ok xs rfl).mpr v
  rw [← skipped xs i 255 t miss] at a
  have bad := (ok (xs.set i 255) (by simp)).mp a
  apply noFF ((local_iff_valid _).mpr bad)
  have lt : i < (xs.set i 255).length := by simpa using List.mem_range.mp hi
  have mem := List.getElem_mem lt
  rw [List.getElem_set_self] at mem
  exact mem

theorem lower {xs : List UInt8} {t : Tree} (ok : Correct xs.length t) (v : Valid xs) :
    xs.length ≤ (run xs t).2.length := by
  simpa using List.nodup_range.length_le_of_subset (covers ok v)

private def scanDec (p q r : Nat) (xs : List UInt8) : Decidable (Scan p q r xs) := by
  cases xs with
  | nil => simp only [Scan, Need]; infer_instance
  | cons x xs =>
    letI := scanDec x.toNat p q xs
    simp only [Scan, Need, Second, Cont]
    infer_instance

private def collect (is : List Nat) (f : List UInt8 → Bool) : Tree :=
  match is with
  | [] => .done (f [])
  | i :: js => .ask i fun b => collect js fun bs => f (b.getD 0 :: bs)

private theorem collect_run (xs : List UInt8) (is : List Nat) (f : List UInt8 → Bool) :
    run xs (collect is f) = (f (is.map fun i => xs[i]?.getD 0), is) := by
  induction is generalizing f <;> simp_all [collect, run]

/-- Read each position once, then decide the local characterization. -/
def once (n : Nat) : Tree := collect (List.range n) fun xs =>
  letI := scanDec 0 0 0 xs
  decide (Scan 0 0 0 xs)

theorem tight (n : Nat) : Correct n (once n) ∧
    ∀ xs : List UInt8, (run xs (once n)).2 = List.range n := by
  refine ⟨?_, by simp [once, collect_run]⟩
  intro xs hn
  subst n
  have e : ((List.range xs.length).map fun i => xs[i]?.getD 0) = xs := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [List.getElem?_eq_getElem hi]
  simp only [once, collect_run, e, decide_eq_true_eq]
  exact local_iff_valid xs

end FormLang.Utf8.Reads
