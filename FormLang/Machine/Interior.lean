import FormLang.Machine.PhysicalFetch

namespace FormLang.Machine.Interior
open Proc

private theorem block {f : File} {lo p q : Nat} {xs : List Ins} {tail : Option Ctrl} {t : CPU}
    (low : lo ≤ p) (h : check (text f) tail p xs = some q)
    (pre : PhysicalFetch.Before f (fun _ u => PhysicalFetch.intact f u.f.mem)
      (Block.mk xs tail).cost p t) :
    PhysicalFetch.Before f (fun pc u => lo ≤ pc ∧ pc < q ∧
      ∃ a r, (PhysicalFetch.view f u.f.mem).fetch pc = some (a,r)) (Block.mk xs tail).cost p t := by
  induction xs generalizing p t with
  | nil =>
    cases tail with
    | none => exact True.intro
    | some c =>
      have hit := one_eq.mp (show one (text f) p (.transfer c) = some q from h)
      have := Code.bounded hit
      refine ⟨⟨low, by omega, .transfer c, q, ?_⟩, fun _ _ _ => True.intro⟩
      rw [PhysicalFetch.view_eq pre.1, hit]
  | cons i is ih =>
    have len : (Block.mk (i::is) tail).cost = (Block.mk is tail).cost + 1 := by
      simp [Block.cost, Nat.add_right_comm]
    rw [len, PhysicalFetch.Before] at pre ⊢
    obtain ⟨r, a, b⟩ := Option.bind_eq_some_iff.mp h
    have hit := one_eq.mp a
    have := Code.bounded hit
    have bound := (check_bounds b).1
    have actual : (PhysicalFetch.view f t.f.mem).fetch p = some (.plain i,r) := by
      rw [PhysicalFetch.view_eq pre.1, hit]
    refine ⟨⟨low, by omega, _, _, actual⟩, ?_⟩
    intro s u e
    have next := pre.2 s u e
    cases ex : i.exec t <;> simp [PhysicalFetch.step, tick, actual, ex] at e
    have eq : r = s := e.1
    subst s
    exact ih (by omega) b next

theorem inside {f : File} {d : Site} {t : CPU}
    (h : verify (text f) d.pc d.stmt = some d.fall)
    (pre : PhysicalFetch.Before f (fun _ u => PhysicalFetch.intact f u.f.mem) d.cost d.pc t) :
    PhysicalFetch.Before f (fun pc u => d.pc ≤ pc ∧ pc < d.fall ∧
      ∃ a q, (PhysicalFetch.view f u.f.mem).fetch pc = some (a,q)) d.cost d.pc t :=
  block (Nat.le_refl _) h pre

end FormLang.Machine.Interior
