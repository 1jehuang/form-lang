import FormLang.Machine.StackZone

namespace FormLang.Machine.ZoneFetch
open Proc StackZone
open PhysicalFetch

private theorem block {f : File} {p q : Nat} {xs : List Ins} {tail : Option Ctrl} {t : CPU}
    (h : check (text f) tail p xs = some q)
    (pre : Before f (fun _ u => intact f u.f.mem) (Block.mk xs tail).cost p t)
    (a : Along t xs) : Before f (fun _ u => In u.f) (Block.mk xs tail).cost p t := by
  induction xs generalizing p t with
  | nil =>
    cases tail with
    | none => exact True.intro
    | some c => exact ⟨a, fun _ _ _ => True.intro⟩
  | cons i is ih =>
    have len : (Block.mk (i::is) tail).cost = (Block.mk is tail).cost + 1 := by
      simp [Block.cost, Nat.add_right_comm]
    rw [len, Before] at pre ⊢
    obtain ⟨r, hit, rest⟩ := Option.bind_eq_some_iff.mp h
    have actual : (view f t.f.mem).fetch p = some (.plain i,r) := by
      rw [view_eq pre.1, one_eq.mp hit]
    refine ⟨a.1, ?_⟩
    intro s u e
    have next := pre.2 s u e
    cases ex : i.exec t <;> simp [PhysicalFetch.step, tick, actual, ex] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ih rest next (a.2 _ ex)

theorem seen {f : File} {d : Site} {t : CPU}
    (dec : verify (text f) d.pc d.stmt = some d.fall)
    (init : Before f (fun _ u => intact f u.f.mem) d.cost d.pc t)
    (a : Along t (lower d.stmt).body) : Before f (fun _ u => In u.f) d.cost d.pc t :=
  block dec init a

end FormLang.Machine.ZoneFetch
