import FormLang.Stage2.RegisterGuestTape
import FormLang.Stage2.NamedVectorNames

/-!
# Register and label fields after the slot 8 declaration pass

The dictionary is keyed by the whole spelling, not the position of the
first token. Later passes can change label fields independently. Only the
home field of a present trie node matters to a register lookup.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedParse (Bytes Names Token)
open NamedControl (MarkedRow)
open SelfHost

structure Symbols (d : Dict) (ns vs : Names) (m : Nat → Nat) : Prop where
  table : NamedParse.Table ns
  bank : NamedVector.Bank ns vs
  bounds : ∀ x, d x ≠ 0 → 2000000 ≤ d x ∧ d x + 5 ≤ 2655485
  aligned : ∀ x, d x ≠ 0 → d x % 5 = 0
  unique : ∀ x y, d x ≠ 0 → d x = d y → x = y
  present : ∀ x, x ∈ ns ∨ x ∈ vs → d x ≠ 0
  home : ∀ x, d x ≠ 0 → m (d x + 3) = NamedVector.tag ns vs x

namespace Symbols
variable {d : Dict} {ns vs : Names} {m n : Nat → Nat} {x y : Bytes} {p : Nat}

/-- Equality of the physical token and the interned keyword is equivalent
    to equality of spellings, including for keywords used as label names. -/
theorem name_eq (h : Symbols d ns vs m) (hit : d x ≠ 0) : d x = d y ↔ x = y :=
  ⟨h.unique x y hit, congrArg d⟩

theorem token_eq (h : Symbols d ns vs m) {t : NamedControl.Marked}
    (c : Cell d m p t) (hit : d y ≠ 0) : m p = d y ↔ t.1 = .name y := by
  rw [c.code]
  have ok := c.ok
  have low := (h.bounds _ hit).1
  cases e : t.1 with
  | name x =>
    rw [e] at ok
    rw [Token.name.injEq]
    exact h.name_eq ok
  | lit => simp only [tag]; simp [show 1 ≠ d y by omega]
  | sym =>
    rw [e] at ok
    simp only [known] at ok
    simp only [tag]; simp [show _ ≠ d y from Nat.ne_of_lt (Nat.lt_of_le_of_lt ok.2 (by omega))]
  | eol => simp only [tag]; simp [show 10 ≠ d y by omega]

theorem frameHome (h : Symbols d ns vs m)
    (same : ∀ x, d x ≠ 0 → n (d x + 3) = m (d x + 3)) : Symbols d ns vs n :=
  { h with home := fun x hit => (same x hit).trans (h.home _ hit) }

theorem frame (h : Symbols d ns vs m)
    (same : ∀ i, 2000000 ≤ i → i < 2655485 → n i = m i) : Symbols d ns vs n := by
  apply h.frameHome
  intro x hit
  have := h.bounds _ hit
  exact same _ (by omega) (by omega)

theorem label (h : Symbols d ns vs m) (hit : d x ≠ 0) (pc : Nat) :
    Symbols d ns vs (Isa.upd m (d x + 4) pc) := by
  apply h.frameHome
  intro y there
  have a := h.aligned _ hit
  have b := h.aligned _ there
  exact ite_eq_right (show d y + 3 ≠ d x + 4 by omega)

theorem scalar (h : Symbols d ns vs m) (i : Fin ns.length) :
    m (d (ns.get i) + 3) = i.val + 1 := by
  have mem := List.get_mem ns i
  have miss : ns.get i ∉ vs := fun inV => (h.bank.2.2 _ inV).2 mem
  rw [h.home _ (h.present _ (.inl mem)), NamedVector.tag,
    ite_eq_left ((NamedParse.field_zero _ _).mpr miss)]
  exact (NamedParse.field_home h.table i).1

theorem vector (h : Symbols d ns vs m) (i : Fin vs.length) :
    m (d (vs.get i) + 3) = 33 + i.val := by
  have mem := List.get_mem vs i
  have declared : NamedVector.Declared ns vs :=
    ⟨h.table, List.ne_nil_of_mem mem, h.bank⟩
  exact (h.home _ (h.present _ (.inr mem))).trans (declared.vector i).1

theorem zero (h : Symbols d ns vs m) (hit : d x ≠ 0) :
    m (d x + 3) = 0 ↔ x ∉ ns ∧ x ∉ vs := by rw [h.home _ hit, NamedVector.tag_zero]

/-- Both physical tests performed at `atom`, together with the exact
    zero-based index used by `combine` on the successful branch. -/
theorem lookup_scalar (h : Symbols d ns vs m) (hit : d x ≠ 0) :
    m (d x + 3) ≠ 0 ∧ m (d x + 3) < 33 ↔
      ∃ i, NamedParse.resolve ns x = some i ∧ m (d x + 3) - 1 = i.val := by
  constructor
  · rintro ⟨nz, low⟩
    have inside : x ∈ ns := by
      by_cases no : x ∈ ns
      · exact no
      by_cases inV : x ∈ vs
      · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp inV
        rw [h.vector] at low
        omega
      exact False.elim (nz ((h.zero hit).mpr ⟨no, inV⟩))
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp inside
    exact ⟨i, (NamedParse.resolve_iff h.table.1 _ _).mpr rfl, by rw [h.scalar]; omega⟩
  · rintro ⟨i, atIndex, _⟩
    rw [(NamedParse.resolve_iff h.table.1 _ _).mp atIndex, h.scalar]
    have := h.table.2.1
    omega

theorem lookup_vector (h : Symbols d ns vs m) (hit : d x ≠ 0) :
    33 ≤ m (d x + 3) ↔
      ∃ i, NamedParse.resolve vs x = some i ∧ m (d x + 3) - 33 = i.val := by
  rw [h.home _ hit]
  by_cases nonempty : vs ≠ []
  · exact NamedVector.Declared.lookup ⟨h.table, nonempty, h.bank⟩ x
  have empty : vs = [] := by simpa using nonempty
  subst vs
  rw [(NamedParse.resolve_none [] x).mpr (by simp), NamedVector.tag,
    ite_eq_left ((NamedParse.field_zero [] _).mpr (by simp))]
  have := h.table.2.1
  unfold NamedParse.field
  cases NamedParse.resolve ns x <;> simp <;> omega

theorem home_bound (h : Symbols d ns vs m) (hit : d x ≠ 0) :
    m (d x + 3) ≤ 26 ∨ 33 ≤ m (d x + 3) ∧ m (d x + 3) ≤ 48 := by
  by_cases large : 33 ≤ m (d x + 3)
  · obtain ⟨i, _, hi⟩ := (h.lookup_vector hit).mp large
    have := h.bank.2.1
    right; omega
  by_cases z : m (d x + 3) = 0
  · left; omega
  obtain ⟨i, _, hi⟩ := (h.lookup_scalar hit).mp ⟨z, by omega⟩
  have := h.table.2.1
  left; omega

end Symbols

namespace Pass

def slots (vs : Names) : Nat := if vs = [] then 0 else 10 + vs.length

def vinit (vs : Names) : List Nat := if vs = [] then [] else [16, vs.length, 0, 0]

def fences (k : Nat) : List Nat := (List.replicate k [5, 0, 0, 0]).flatten

def lastLF (ns vs : Names) := 1500012 + 3 * (1 + ns.length + if vs = [] then 0 else 2 + vs.length)

theorem fences_succ (k : Nat) : fences (k+1) = [5, 0, 0, 0] ++ fences k := by
  rw [fences, List.replicate_succ, List.flatten_cons]; rfl

theorem fences_length (k : Nat) : (fences k).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fences_succ, List.length_append, ih]; simp [Nat.mul_succ, Nat.add_comm]

end Pass

/-- Entry to the statement parser. The pointer still addresses the LF
    ending the last declaration, not the first token of the first command. -/
structure ReadyBody (d : Dict) (ns vs : Names) (rs : List MarkedRow) (s : St) : Prop where
  symbols : Symbols d ns vs s.mem
  labels : ∀ x, d x ≠ 0 → s.mem (d x + 4) = 0
  keys : Keys d s.mem
  split : s.mem 524285 = 0
  total : s.mem 524287 = 0
  count : s.regs R.count = ns.length
  p : s.regs R.p = Pass.lastLF ns vs
  tape : Tape d s.mem (s.regs R.p) (lf :: lines rs)
  stop : s.mem (s.regs R.p + 3 * (lf :: lines rs).length) = 0
  room : s.regs R.p + 3 * (lf :: lines rs).length < 2000000
  pc : s.regs R.pc = 10000 + 4 * Pass.slots vs
  gap : s.regs R.gap = s.regs R.pc
  cursor : s.regs R.cursor = 1048576 + (Pass.vinit vs).length
  records : At s.mem 1048576 (Pass.vinit vs)
  code : At s.mem 10000 (Pass.fences (Pass.slots vs))

theorem ReadyBody.lower {d ns vs rs s} (ready : ReadyBody d ns vs rs s) :
    1500012 ≤ s.regs R.p := by rw [ready.p]; exact Nat.le_add_right _ _

end FormLang.Stage2.RegisterGuest
