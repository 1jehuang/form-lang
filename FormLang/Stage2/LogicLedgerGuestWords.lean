import FormLang.Stage2.LogicLedgerGuest
import FormLang.Stage2.LogicInstanceGuestCore

/-!
# Reading a ledger claim back from the guest's words

These are the *pre-erasure* words at `suffix`. The private key chain is
not part of the published deduction frame. Every pointer below is checked
against its allocated arena, so a matching triple in stale RAM is not enough.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open LogicSource (Bytes)
open Radix Tactics Instances

namespace Ledger

/-- Follow the actual third word to the next key. Zero terminates the list. -/
def KeyWords (s : St) : List Nat → Nat → Prop
  | [], p => p = 0
  | a :: tail, p => Private s p ∧ s.mem (p+524288) = 5 ∧ s.mem (p+524289) = a ∧
      3000000 ≤ a ∧ KeyWords s tail (s.mem (p+524290))

def BaseWords (s : St) : List Nat → Nat → Prop
  | [], p => ∃ u, Original s u 0 1 0 ∧ Original s p 1 u u
  | a :: tail, p => ∃ k, KeyWords s (a :: tail) k ∧ Original s p 0 k 0

/-- The head conjunction uses a *shared* atom with key 2 and retains the
entire list in the right operand. Only the nil pass can remove a name. -/
def Words (s : St) (mode v : Nat) : List Nat → Nat → Prop
  | [], p => BaseWords s [] p
  | a :: tail, p =>
    if mode = 1 ∧ a = v then BaseWords s tail p
    else if mode = 2 ∧ a = v then
      ∃ head q, Original s head 0 2 0 ∧ BaseWords s (a :: tail) q ∧ Original s p 2 head q
    else BaseWords s (a :: tail) p

end Ledger

variable {addr : Names} {initial : RAM} {s : St} {f : Table} {a b tag p q mode v : Nat}
  {w : Bytes} {ws vs : List Bytes}

theorem Key.physical_iff (inv : Inv addr s f) :
    Key addr f ws p ↔ Ledger.KeyWords s (ws.map addr) p := by
  induction ws generalizing p with
  | nil =>
    change Key addr f [] p ↔ p = 0
    constructor
    · intro key; cases key; rfl
    · rintro rfl; exact .nil
  | cons w ws ih =>
    rw [List.map_cons, Ledger.KeyWords]
    constructor
    · intro key
      cases key with
      | cons live rest row =>
        obtain ⟨op, hd, tl⟩ := row.physical inv (by decide)
        rw [tl]
        exact ⟨row.privateRow inv, op, hd, (inv.names live).1, ih.mp rest⟩
    · rintro ⟨priv, op, hd, lo, tail⟩
      refine .cons (by omega) (ih.mpr tail) ?_
      obtain ⟨eq, nz⟩ := (inv.physical_iff (p := p) (a := addr w) (b := s.mem (p+524290))
        (tag := 5) (by decide)).mpr ⟨.inr priv, op, hd, rfl⟩
      exact ⟨eq, nz⟩

/-- A nonempty list key can neither name a public formula nor alias a
trie entry, the private unit, or the private head. -/
theorem Key.scope (key : Key addr f (w :: ws) p) (inv : Inv addr s f) :
    Private s p ∧ 2 < p ∧ (∀ q, Public s q → q + 3 ≤ p) ∧
      ∀ u, addr u ≠ 0 → p + 3 ≤ addr u := by
  have priv := ((Key.physical_iff inv).mp key).1
  have := priv.1
  have := priv.2.1
  have := inv.layout.lists.2.1
  have := inv.layout.bounds.2
  refine ⟨priv, by omega, ?_, ?_⟩
  · intro q pub; have := pub.2.1; omega
  · intro u live; have := (inv.names live).1; omega

/-- Both directions of sharing, including arbitrarily long common spelling
prefixes. No numeric keyword hash participates in this comparison. -/
theorem Key.canonical (left : Key addr f ws p) (right : Key addr f vs q)
    (inv : Inv addr s f) (dict : Dictionary initial addr) : p = q ↔ ws = vs := by
  induction left generalizing vs q with
  | nil =>
    cases right with
    | nil => exact iff_of_true rfl rfl
    | cons _ _ hit => exact iff_of_false (Ne.symm hit.live) nofun
  | cons live _ row ih =>
    cases right with
    | nil => exact iff_of_false row.live nofun
    | cons live' rest row' =>
      have nz := row.found.symm ▸ row.live
      rw [← row.found, ← row'.found, inv.canonical nz (by decide) (by decide),
        dict.inj live live', ih rest, List.cons.injEq]
      simp

private theorem public_iff (inv : Inv addr s f) (small : tag < 5) :
    Hit f tag a b p ↔ Original s p tag a b := by
  refine ⟨fun hit => .hit inv hit small, fun row => ?_⟩
  have eq : s.mem (p+524288) = tag ∧ s.mem (p+524289) = a ∧ s.mem (p+524290) = b := by
    simpa [fields] using row.words
  obtain ⟨found, nz⟩ := (inv.physical_iff (p := p) (a := a) (b := b) (tag := tag)
    (by omega)).mpr ⟨.inl row.row, eq⟩
  exact ⟨found, nz⟩

theorem Base.physical_iff (inv : Inv addr s f) :
    Base addr f ws p ↔ Ledger.BaseWords s (ws.map addr) p := by
  constructor
  · intro base
    cases base with
    | unit atom imp => exact ⟨_, .hit inv atom (by decide), .hit inv imp (by decide)⟩
    | list key atom => exact ⟨_, (Key.physical_iff inv).mp key, .hit inv atom (by decide)⟩
  · cases ws with
    | nil =>
      rintro ⟨_, atom, imp⟩
      exact .unit ((public_iff inv (by decide)).mpr atom) ((public_iff inv (by decide)).mpr imp)
    | cons =>
      rintro ⟨_, key, atom⟩
      exact .list ((Key.physical_iff inv).mpr key) ((public_iff inv (by decide)).mpr atom)

theorem LedgerValue.physical_iff (inv : Inv addr s f) :
    LedgerValue addr f mode v ws p ↔ Ledger.Words s mode v (ws.map addr) p := by
  constructor
  · intro value
    cases value with
    | empty base => exact (Base.physical_iff inv).mp base
    | keep keep skip base =>
      rw [List.map_cons, Ledger.Words, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact (Base.physical_iff inv).mp base
    | drop one same base =>
      rw [List.map_cons, Ledger.Words, ite_eq_left ⟨one, same⟩]
      exact (Base.physical_iff inv).mp base
    | prepend two same head base conj =>
      rw [List.map_cons, Ledger.Words, ite_eq_right (by omega), ite_eq_left ⟨two, same⟩]
      exact ⟨_, _, .hit inv head (by decide), (Base.physical_iff inv).mp base,
        .hit inv conj (by decide)⟩
  · cases ws with
    | nil => exact fun words => .empty ((Base.physical_iff inv).mpr words)
    | cons w ws =>
      rw [List.map_cons, Ledger.Words]
      split
      · rename_i drop
        exact fun base => .drop drop.1 drop.2 ((Base.physical_iff inv).mpr base)
      split
      · rename_i add
        rintro ⟨_, _, head, base, conj⟩
        exact .prepend add.1 add.2 ((public_iff inv (by decide)).mpr head)
          ((Base.physical_iff inv).mpr base) ((public_iff inv (by decide)).mpr conj)
      · exact fun base => .keep (by omega) (by omega) ((Base.physical_iff inv).mpr base)

/-- A direct observation in the output memory of the actual `holds` cut,
without indexing the physical claim by the interner's ghost table. -/
theorem ledger_words_or_reject (C : Context addr) (ready : Ready addr s f)
    {pick : Option Bytes} (dir : Directive addr s pick) {stop : Nat} {xs : List Raw}
    (tape : Tape s.mem addr (s.regs R.tok) stop (.good .openList :: xs)) :
    Rejected B.holds s ∨ ∃ t g ws ys, Run B.holds s B.suffix t ∧ Ready addr t g ∧
      Tape t.mem addr (t.regs R.tok) stop ys ∧ Ledger.Consumed xs ys ws ∧
      LedgerReturn addr s t f g pick xs ys ws ∧
      Ledger.Words t (s.regs R.mode) (s.regs R.variableId) (ws.map addr) (t.regs R.node) := by
  rcases ledger_prefix_or_reject C ready dir tape with bad | ⟨t, g, ws, ys, run, post, tail, read, ret⟩
  · exact .inl bad
  exact .inr ⟨t, g, ws, ys, run, post, tail, read, ret, (LedgerValue.physical_iff post.inv).mp ret.value⟩

end FormLang.Stage2.LogicParserGuest.Climb
