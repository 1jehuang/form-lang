import FormLang.Machine.RowOrigin
import FormLang.Machine.Relocate

/-! A source row and its linked block have the same index.  In particular,
no entry, call result or repeated source statement can be silently omitted. -/
namespace FormLang.Machine.RowSite
open Proc

private theorem indexed {l : Layout} {bs : List Pending} {ss : List Site}
    (r : Relocate.List.Forall₂ (Linked l) bs ss) :
    ss.length = bs.length ∧ ∀ (n : Nat) s, ss[n]? = some s → ∃ b, bs[n]? = some b ∧ Linked l b s := by
  induction r with
  | nil => simp
  | cons link _ ih =>
    refine ⟨congrArg Nat.succ ih.1, ?_⟩
    intro n s e
    cases n with
    | zero => cases e; exact ⟨_,rfl,link⟩
    | succ n => exact ih.2 n s e

variable {ds : List Definition} {raw : List Proc.Symbol} {l : Layout}
  {bs : List Pending} {ss : List Site}

structure Ordered (ds : List Definition) (l : Layout) (bs : List Pending)
    (ss : List Site) : Prop where
  length : ss.length = (ds.flatMap RowOrigin.rows).length
  rowAt : ∀ {n : Nat} {s : Site}, ss[n]? = some s →
    ∃ b, bs[n]? = some b ∧ Linked l b s ∧ (ds.flatMap RowOrigin.rows)[n]? = some (s.owner,b.line)

theorem ordered (a : RowOrigin.Aligned ds raw l bs) (r : blocks l bs = .ok ss) :
    Ordered ds l bs ss := by
  obtain ⟨len,atSite⟩ := indexed (Relocate.blocks_ok r)
  constructor
  · rw [← a.order,List.length_map,len]
  intro n s e
  obtain ⟨b,m,h⟩ := atSite n s e
  refine ⟨b,m,h,?_⟩
  rw [← a.order,List.getElem?_map,m,show s.owner = b.owner from congrArg Prod.fst h.1]
  rfl

theorem Ordered.siteAt (a : Ordered ds l bs ss) {n : Nat} {owner line}
    (m : (ds.flatMap RowOrigin.rows)[n]? = some (owner,line)) :
    ∃ s b, ss[n]? = some s ∧ bs[n]? = some b ∧ Linked l b s ∧ s.owner = owner ∧ b.line = line := by
  have lt : n < ss.length := by
    rw [a.length]
    exact (List.getElem?_eq_some_iff.mp m).choose
  have e := List.getElem?_eq_getElem lt
  obtain ⟨b,p,h,r⟩ := a.rowAt e
  rw [m] at r
  have eq := Prod.mk.inj (Option.some.inj r.symm)
  exact ⟨_,b,e,p,h,eq⟩

end FormLang.Machine.RowSite
