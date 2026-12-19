import FormLang.Machine.PagedUser

namespace FormLang.Machine.UserWriteAtomic
open Proc Session EndToEnd SourceClock UserWalk UserWindow PagedUser

variable {m : RAM} {cr3 : Word} {v ps : Bytes} {tables : Nat → Prop}

/-- Zero-based first miss, or the length if every translation succeeds. -/
def accepted (cr3 : Word) (m : RAM) : Bytes → Nat
  | [] => 0
  | (a,_) :: xs => match walk m cr3 a with
    | none => 0
    | some _ => accepted cr3 m xs + 1

private theorem split_miss (h : snapshot cr3 m v = none) :
    ∃ pre a b post log, v = pre ++ (a,b) :: post ∧
      snapshot cr3 m pre = some log ∧ walk m cr3 a = none := by
  induction v with
  | nil => simp [snapshot] at h
  | cons w xs ih =>
    obtain ⟨x,y⟩ := w
    cases hit : walk m cr3 x with
    | none => exact ⟨[],x,y,xs,[],rfl,rfl,hit⟩
    | some p =>
      cases tail : snapshot cr3 m xs with
      | some l => simp [snapshot,hit,tail] at h
      | none =>
        obtain ⟨pre,a,b,post,l,rfl,ok,bad⟩ := ih tail
        exact ⟨(x,y)::pre,a,b,post,(p,y)::l,rfl,by simp [snapshot,hit,ok],bad⟩

/-- Every valid split forces failure and the same prefix length. -/
theorem denied_index (own : UserTables.Owns tables m cr3) (pre post : Bytes)
    {a b} (ok : route cr3 m pre = some ps) (bad : walk m cr3 a = none) :
    route cr3 m (pre ++ (a,b)::post) = none ∧
    accepted cr3 m (pre ++ (a,b)::post) = pre.length := by
  rw [(fixed own pre).1] at ok
  rw [(fixed own _).1]
  induction pre generalizing ps with
  | nil => simp [snapshot,accepted,bad]
  | cons w xs ih =>
    obtain ⟨x,y⟩ := w
    simp [snapshot,Option.bind_eq_some_iff] at ok
    obtain ⟨p,hit,l,tail,rfl⟩ := ok
    obtain ⟨fail,len⟩ := ih tail
    simp [snapshot,accepted,hit,fail,len]

/-- Table ownership lets us diagnose a live failure in the initial RAM. -/
theorem first_denied (own : UserTables.Owns tables m cr3) :
    route cr3 m v = none ↔ ∃ pre a b post log, v = pre ++ (a,b) :: post ∧
      route cr3 m pre = some log ∧ walk m cr3 a = none := by
  constructor
  · intro h
    rw [(fixed own v).1] at h
    obtain ⟨pre,a,b,post,l,eq,ok,bad⟩ := split_miss h
    exact ⟨pre,a,b,post,l,eq,(fixed own pre).1.trans ok,bad⟩
  · rintro ⟨pre,a,b,post,l,rfl,ok,bad⟩
    exact (denied_index own pre post ok bad).1

/-- Pure buffered delivery only. No rollback of hardware stores is implied. -/
def commit (cr3 : Word) (m : RAM) (v : Bytes) : RAM :=
  match route cr3 m v with
  | none => m
  | some log => update (high log) m

theorem rejected (h : route cr3 m v = none) : commit cr3 m v = m := by
  simp [commit,h]

theorem mapped (own : UserTables.Owns tables m cr3) (h : snapshot cr3 m v = some ps) :
    commit cr3 m v = update (high ps) m := by
  simp [commit,(fixed own v).1,h]

end FormLang.Machine.UserWriteAtomic
