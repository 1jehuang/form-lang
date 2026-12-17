import FormLang.Stage2.RegisterGuestRun
import FormLang.Stage2.NamedControlLex
import FormLang.Stage1.Run

/-! Interfaces of the two inner loops of the running register lexer.
The scanner needs full spelling identity and a bound on trie growth, not a
particular tree representation. The trie invariant has to be established
from the one cleared root pointer, even on a dirty initial heap. -/
namespace FormLang.Stage2.RegisterGuest
open SelfHost NamedParse

/-- A zero tag means absent. Each positive tag is a physical node address. -/
abbrev Dict := Bytes → Nat

def Extends (d e : Dict) : Prop := ∀ x, d x ≠ 0 → e x = d x

theorem Extends.refl (d : Dict) : Extends d d := fun _ _ => rfl

theorem Extends.trans {d e f : Dict} (a : Extends d e) (b : Extends e f) : Extends d f := by
  intro x h
  exact (b x (by rwa [a x h])).trans (a x h)

/-- Five cells per trie node. The last two cells are available for later
register and label binding. Prefixes are allowed in the dictionary too. -/
structure Table (d : Dict) (heap : Nat) (m : Nat → Nat) : Prop where
  floor : 2000000 ≤ heap
  bounds : ∀ x, d x ≠ 0 → 2000000 ≤ d x ∧ d x + 5 ≤ heap
  aligned : ∀ x, d x ≠ 0 → d x % 5 = 0
  unique : ∀ x y, d x ≠ 0 → d x = d y → x = y
  clear : ∀ x, d x ≠ 0 → m (d x + 3) = 0 ∧ m (d x + 4) = 0

/-- Return from the decimal loop just before it writes the token triple. -/
structure NumberPost (s t : St) (len v : Nat) : Prop where
  mem : t.mem = s.mem
  cursor : t.regs R.cursor = s.regs R.cursor
  heap : t.regs R.heap = s.regs R.heap
  gap : t.regs R.gap = s.regs R.gap
  start : t.regs R.start = s.regs R.start
  p : t.regs R.p = s.regs R.p + len
  val : t.regs R.val = v

def NumberCut : Prop := ∀ {s : St} {c stop v : Nat} {cs : Bytes},
  Decimal (c :: cs) v → ¬Digit stop → At s.mem (s.regs R.p) ((c :: cs) ++ [stop]) →
  s.regs R.ch = c → ∃ t, Run B.numeral s B.literal t ∧ NumberPost s t (c :: cs).length v

/-- Low addresses except the root are unchanged, in particular both input
streams, status cells and previously emitted tokens. -/
structure NamePost (d e : Dict) (s t : St) (x : Bytes) : Prop where
  same : ∀ i, i < 2000000 → i ≠ 5050 → t.mem i = s.mem i
  cursor : t.regs R.cursor = s.regs R.cursor
  gap : t.regs R.gap = s.regs R.gap
  start : t.regs R.start = s.regs R.start
  p : t.regs R.p = s.regs R.p + x.length
  growth : t.regs R.heap ≤ s.regs R.heap + 5 * x.length
  keep : Extends d e
  present : e x ≠ 0
  name : t.regs R.name = e x

/-- The identifier cut consumes exactly one maximal name, leaving its
first delimiter for the next scan. It works in either source region. -/
structure TrieCut (Inv : Dict → Nat → (Nat → Nat) → Prop) : Prop where
  init : ∀ {m : Nat → Nat}, m 5050 = 0 → Inv (fun _ => 0) 2000000 m
  frame : ∀ {d h m m'}, Inv d h m → m' 5050 = m 5050 →
    (∀ i, 2000000 ≤ i → i < h → m' i = m i) → Inv d h m'
  sound : ∀ {d h m}, Inv d h m → Table d h m
  intern : ∀ {s : St} {d : Dict} {x : Bytes} {stop : Nat},
    Inv d (s.regs R.heap) s.mem → Identifier x → ¬Part stop →
    At s.mem (s.regs R.p) (x ++ [stop]) →
    (s.regs R.p + x.length < 5050 ∨
      5050 < s.regs R.p ∧ s.regs R.p + x.length < 2000000) →
    ∃ e t, Run B.scan s B.name_token t ∧ Inv e (t.regs R.heap) t.mem ∧ NamePost d e s t x

end FormLang.Stage2.RegisterGuest
