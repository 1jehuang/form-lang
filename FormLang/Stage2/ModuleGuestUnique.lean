import FormLang.Stage2.ModuleGuestExecute

/-! A reached label determines one suffix. Therefore any complete path
from the given input, not only the constructed witness, returns the same
source state. This also separates the success and diagnostic theorems. -/
namespace FormLang.Stage2.ModuleGuest
open NamedControl
open ProofSource (Planned)

private theorem same_target {p q a b : Cursor} {x : NamedParse.Bytes}
    (unique : (labels (p ++ .label x :: a)).Nodup)
    (eq : p ++ .label x :: a = q ++ .label x :: b) : a = b := by
  have late (r : Cursor) (l : Cmd 23) (tail : Cursor) :
      (labels (l :: r ++ .label x :: tail)).Nodup → l ≠ .label x := by
    rintro h rfl
    rw [List.cons_append,labels,List.filterMap_cons,Cmd.binds,List.nodup_cons] at h
    exact h.1 (label_mem.mpr (by simp))
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact (List.cons.inj eq).2
    | cons h q => exact False.elim (late q h b (eq ▸ unique) (List.cons.inj eq.symm).1)
  | cons h p ih =>
    cases q with
    | nil => exact False.elim (late p h a unique (List.cons.inj eq).1)
    | cons l q =>
      apply ih _ (List.cons.inj eq).2
      rw [List.cons_append,labels,List.filterMap_cons] at unique
      split at unique
      · exact unique
      · exact (List.nodup_cons.mp unique).2

set_option maxRecDepth 4096 in
private theorem distinct : (labels B.entry).Nodup := by decide +kernel

variable {s t u : St} {p q r : Cursor}

private theorem deterministic {c d} (left : Step B.entry p s q t c)
    (right : Step B.entry p s r u d) : q = r ∧ t = u := by
  cases left with
  | jump h => cases right with
    | jump g => exact ⟨same_target (h ▸ distinct) (h.symm.trans g),rfl⟩
  | yes h hit => cases right with
    | yes g _ => exact ⟨same_target (h ▸ distinct) (h.symm.trans g),rfl⟩
    | no miss => rw [hit] at miss; contradiction
  | no miss => cases right with
    | yes _ hit => rw [hit] at miss; contradiction
    | no => exact ⟨rfl,rfl⟩
  | scalar | label => cases right; exact ⟨rfl,rfl⟩

theorem Run.after (whole : Run p s B.halt u) (part : Run p s q t) : Run q t B.halt u := by
  obtain ⟨_,path⟩ := part
  induction path with
  | refl => exact whole
  | step one _ ih =>
    obtain ⟨_,rest⟩ := whole
    cases rest with
    | refl => cases one
    | step first tail =>
      obtain ⟨rfl,rfl⟩ := deterministic one first
      exact ih ⟨_,tail⟩

theorem Run.unique (a : Run p s B.halt t) (b : Run p s B.halt u) : t = u := by
  obtain ⟨_,path⟩ := b.after a
  cases path with
  | refl => rfl
  | step one _ => cases one

theorem Run.result {imp root plan} (path : Run B.entry s B.halt t)
    (ok : Planned true imp root plan) (input : Input imp root s) : Result plan s t := by
  obtain ⟨_,actual,out⟩ := run ok input
  exact actual.unique path ▸ out

end FormLang.Stage2.ModuleGuest
