import FormLang.Stage2.LogicLedgerGuestWords
import FormLang.Stage2.LogicFormulaGuestValue

/-!
# A single numbering for all three passes

Membership of a name in the dictionary and the allocated private list rows
justify the two disjoint kinds of non-reserved atom payloads. The guest
numbers are not the symbolic numbers used by `LogicLedger.translate`.
A function from payload to symbolic number suffices, even for erased rows
unreachable from the final goal. It is derived here, not a guest input.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck LogicLedger
open LogicSource (Bytes ident ident_inj)

private inductive Denotes (addr : Names) (f : Table) : Nat → Key → Prop where
  | unit : Denotes addr f 1 .unit
  | head : Denotes addr f 2 .head
  | user {w} : addr w ≠ 0 → Denotes addr f (addr w) (.user (ident w))
  | ledger {w ws p} : Climb.Key addr f (w :: ws) p →
      Denotes addr f p (.ledger ((w :: ws).map ident))

variable {addr : Names} {f : Table} {s : St} {initial : RAM} {p q mode v : Nat}
  {k k' : Key} {ks : List Key} {e : Nat → Nat} {w : Bytes} {ws : List Bytes} {m : Pass}

private theorem Denotes.unique (inv : Inv addr s f) (dict : Dictionary initial addr)
    (l : Denotes addr f p k) (r : Denotes addr f q k') (eq : p = q) : k = k' := by
  cases l with
  | unit | head =>
    cases r with
    | unit | head => first | rfl | contradiction
    | user live => have := dict.bounds live; omega
    | ledger key => have := (key.scope inv).2.1; omega
  | user live =>
    cases r with
    | unit | head => have := dict.bounds live; omega
    | user other => rw [(dict.inj live other).mp eq]
    | ledger key => have := (key.scope inv).2.2.2 _ live; omega
  | ledger key =>
    cases r with
    | unit | head => have := (key.scope inv).2.1; omega
    | user live => have := (key.scope inv).2.2.2 _ live; omega
    | ledger other => rw [(key.canonical other inv dict).mp eq]

/-- Forward map only: pointer equality implies symbolic equality. -/
structure Numbering (addr : Names) (f : Table) (ks : List Key) (e : Nat → Nat) : Prop where
  unit : e 1 = intern ks .unit
  head : e 2 = intern ks .head
  user : ∀ {w}, addr w ≠ 0 → e (addr w) = intern ks (.user (ident w))
  ledger : ∀ {w ws p}, Climb.Key addr f (w :: ws) p →
    e p = intern ks (.ledger ((w :: ws).map ident))

theorem numbering (inv : Inv addr s f) (dict : Dictionary initial addr) (ks : List Key) :
    ∃ e, Numbering addr f ks e := by
  classical
  let e := fun p => if h : ∃ k, Denotes addr f p k then intern ks h.choose else 0
  have use {p k} (h : Denotes addr f p k) : e p = intern ks k := by
    unfold e
    split
    · rename_i existsKey
      rw [Denotes.unique inv dict existsKey.choose_spec h rfl]
    · rename_i none
      exact False.elim (none ⟨_,h⟩)
  exact ⟨e,use .unit,use .head,fun live => use (.user live),fun key => use (.ledger key)⟩

/-- Only *live* spellings are tested for equality to the directive. -/
structure Mode (addr : Names) (mode v : Nat) (m : Pass) : Prop where
  drop : ∀ {w}, addr w ≠ 0 → (mode = 1 ∧ addr w = v ↔ m = .nil (ident w))
  prepend : ∀ {w}, addr w ≠ 0 → (mode = 2 ∧ addr w = v ↔ m = .cons (ident w))

theorem Mode.original : Mode addr 0 v .original := by constructor <;> simp

theorem Mode.nil (dict : Dictionary initial addr) (live : addr w ≠ 0) :
    Mode addr 1 (addr w) (.nil (ident w)) := by
  refine ⟨?_,by simp⟩
  intro u used
  rw [and_iff_right rfl,dict.inj used live,Pass.nil.injEq,ident_inj (dict.id live) (dict.id used)]
  exact eq_comm

theorem Mode.cons (dict : Dictionary initial addr) (live : addr w ≠ 0) :
    Mode addr 2 (addr w) (.cons (ident w)) := by
  refine ⟨by simp,?_⟩
  intro u used
  rw [and_iff_right rfl,dict.inj used live,Pass.cons.injEq,ident_inj (dict.id live) (dict.id used)]
  exact eq_comm

/-- A binder not used by the final root still has an interpretation.
Even if the selected address is absent no fictitious spelling is needed. -/
theorem Mode.exists_pass (dict : Dictionary initial addr) (mode v : Nat) : ∃ m, Mode addr mode v m := by
  by_cases named : ∃ w, addr w ≠ 0 ∧ addr w = v
  · obtain ⟨w,live,rfl⟩ := named
    by_cases drop : mode = 1
    · subst mode; exact ⟨_,.nil dict live⟩
    by_cases prepend : mode = 2
    · subst mode; exact ⟨_,.cons dict live⟩
    exact ⟨.original,by constructor <;> simp [drop,prepend]⟩
  refine ⟨.original,?_,?_⟩
  all_goals
    intro u live
    exact iff_of_false (fun h => named ⟨u,live,h.2⟩) nofun

private theorem base_value (inv : Inv addr s f) (num : Numbering addr f ks e)
    (val : Climb.Base addr f ws p) : Seen e s p (formulaOps.base ks (ws.map ident)) := by
  cases val with
  | unit atom imp =>
    have unit := Seen.atom (e := e) (Original.hit inv atom (by decide))
    rw [num.unit] at unit
    exact .imp (.hit inv imp (by decide)) unit unit
  | list key atom =>
    have value := Seen.atom (e := e) (Original.hit inv atom (by decide))
    rw [num.ledger key] at value
    exact value

theorem ledger_value (inv : Inv addr s f) (num : Numbering addr f ks e)
    (pass : Mode addr mode v m) (live : ∀ w ∈ ws, addr w ≠ 0)
    (val : Climb.LedgerValue addr f mode v ws p) :
    Seen e s p (formulaOps.expand ks m (ws.map ident)) := by
  cases val with
  | empty base => cases m <;> exact base_value inv num base
  | @keep w ws _ noNil noCons base =>
    have used := live w (.head _)
    have nd : m ≠ .nil (ident w) := fun eq => noNil.elim (fun ne => ne ((pass.drop used).mpr eq).1)
      (fun ne => ne ((pass.drop used).mpr eq).2)
    have nc : m ≠ .cons (ident w) := fun eq => noCons.elim
      (fun ne => ne ((pass.prepend used).mpr eq).1) (fun ne => ne ((pass.prepend used).mpr eq).2)
    cases m with
    | original => exact base_value inv num base
    | nil x =>
      have ne : ident w ≠ x := fun eq => nd (congrArg Pass.nil eq.symm)
      rw [List.map_cons,Ops.expand,ite_eq_right ne]; exact base_value inv num base
    | cons x =>
      have ne : ident w ≠ x := fun eq => nc (congrArg Pass.cons eq.symm)
      rw [List.map_cons,Ops.expand,ite_eq_right ne]; exact base_value inv num base
  | drop nil eq base =>
    rw [(pass.drop (live _ (.head _))).mp ⟨nil,eq⟩,List.map_cons,Ops.expand,ite_eq_left rfl]
    exact base_value inv num base
  | prepend cons eq atom base conj =>
    rw [(pass.prepend (live _ (.head _))).mp ⟨cons,eq⟩,List.map_cons,Ops.expand,ite_eq_left rfl]
    have head := Seen.atom (e := e) (Original.hit inv atom (by decide))
    rw [num.head] at head
    exact .conj (.hit inv conj (by decide)) head (base_value inv num base)

end FormLang.Stage2.LogicParserGuest.Instances
