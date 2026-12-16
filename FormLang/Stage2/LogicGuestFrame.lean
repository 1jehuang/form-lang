import FormLang.Stage2.AffineGuestLoops
import FormLang.Stage2.LogicCheck

/-! Structural conditions for the packed logic guest. The arena is just a set
of readable pointers, with closure under the edges followed by the guest.
It need not even be acyclic. No correspondence to formulas is needed. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost SelfHost.Stage1 AffineGuest LogicCheck

/-- `P` can overapproximate the reachable arena. Neither injectivity,
non-overlap of nodes and tables, nor distinct children are required. -/
structure Arena (w : Frame) (P : Nat → Prop) : Prop where
  span : base + w.length ≤ window
  words : ∀ x ∈ w, x < 2^64
  node : ∀ ⦃p⦄, P p → ∃ tag a b, triple w p = some (tag,a,b)
  children : ∀ ⦃p tag a b⦄, P p → triple w p = some (tag,a,b) →
    tag = 1 ∨ tag = 2 → P a ∧ P b
  row : ∀ ⦃p t size i⦄, P p → triple w p = some (3,t,size) → 0 < i → i ≤ size →
    ∃ q, word w (t + (i-1)) = some q ∧ P q

/-- The header and declared triples must decode. This only checks the
8192-record limit, triple availability and opcodes 0..7. Unused operands
are arbitrary words. No tactic is required to succeed. -/
def Framed (w : Frame) : Prop :=
  (∃ P p, Arena w P ∧ w[1]? = some p ∧ P p) ∧ ∃ ts, script w = some ts

/-- Package immutable parameters once, not as additional machine state. -/
structure Layout where
  frame : Frame
  ptr : Nat → Prop
  root : Nat
  arena : Arena frame ptr
  entry : frame[1]? = some root
  valid : ptr root

abbrev Mem := Nat → Nat

variable {d : Layout} {m : Mem} {p tag a b : Nat}

theorem array_read {w : Frame} (input : At m base w) {i x : Nat} (hit : w[i]? = some x) :
    m (base + i) = x := by
  obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp hit
  exact (input i h).trans eq

theorem read_word (d : Layout) (input : At m base d.frame) (h : word d.frame p = some a) :
    p < window ∧ m p = a ∧ a < 2^64 := by
  unfold word at h
  split at h <;> try contradiction
  rename_i lo
  have span := d.arena.span
  have idx := (List.getElem?_eq_some_iff.mp h).choose
  have read := array_read input h
  rw [Nat.add_sub_of_le lo] at read
  exact ⟨by omega, read, d.arena.words _ (List.mem_of_getElem? h)⟩

theorem read_triple (d : Layout) (input : At m base d.frame)
    (h : triple d.frame p = some (tag,a,b)) :
    p + 2 < window ∧ m p = tag ∧ m (p+1) = a ∧ m (p+2) = b ∧
      tag < 2^64 ∧ a < 2^64 ∧ b < 2^64 := by
  unfold triple at h
  obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,r0,b0⟩ := read_word d input hx
  obtain ⟨_,r1,b1⟩ := read_word d input hy
  obtain ⟨span,r2,b2⟩ := read_word d input hz
  exact ⟨span,r0,r1,r2,b0,b1,b2⟩

/-- A streaming cursor into the very same frame as `LogicCheck.script`. -/
def Stream (w : Frame) (pc : Nat) : List Tactic → Prop
  | [] => True
  | t :: ts => (triple w pc).bind decode = some t ∧ Stream w (pc + 3) ts

private theorem stream_aux {w : Frame} {n pc : Nat} {ts : List Tactic}
    (h : (List.range n).mapM (fun i => (triple w (pc + 3*i)).bind decode) = some ts) :
    n = ts.length ∧ Stream w pc ts := by
  induction n generalizing pc ts with
  | zero => cases h; exact ⟨rfl, trivial⟩
  | succ n ih =>
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map] at h
    obtain ⟨t,head,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest,tail,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [Function.comp_def, show ∀ i, pc + 3 * Nat.succ i = pc + 3 + 3*i by intro i; omega]
      at tail
    obtain ⟨count,more⟩ := ih tail
    exact ⟨congrArg Nat.succ count, by simpa using head, more⟩

theorem script_stream {w : Frame} {ts : List Tactic} (h : script w = some ts) :
    w[0]? = some ts.length ∧ ts.length ≤ 8192 ∧ Stream w (base+2) ts := by
  unfold script at h
  obtain ⟨n,first,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp h
  have ok : n ≤ 8192 := by
    by_cases hn : n ≤ 8192
    · exact hn
    · simp [guard, hn] at test
  obtain ⟨rfl,more⟩ := stream_aux h
  exact ⟨first,ok,more⟩

end FormLang.Stage2.LogicGuest
