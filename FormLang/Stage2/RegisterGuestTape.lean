import FormLang.Stage2.RegisterGuestTable

/-! The slot 8 token buffer. Only literal tokens define the third cell.
The same full-byte dictionary resolves both the four keyword triples and
every source name. `ReadyRows` is the actual `B.declaration` cut, after a
possible final LF and the single-cell terminator have been written. -/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Marked MarkedRow)
open NamedParse (Token registers ifKey gotoKey vectors)

def tag (d : Dict) : Token → Nat
  | .name x => d x
  | .lit _ => 1
  | .sym c => c
  | .eol => 10

def known (d : Dict) : Token → Prop
  | .name x => d x ≠ 0
  | .lit v => v < 2^64
  | .sym c => 32 < c ∧ c ≤ 127
  | .eol => True

structure Cell (d : Dict) (m : Nat → Nat) (p : Nat) (t : Marked) : Prop where
  code : m p = tag d t.1
  gap : m (p+1) = t.2.toNat
  data : ∀ v, t.1 = .lit v → m (p+2) = v
  ok : known d t.1

def Tape (d : Dict) (m : Nat → Nat) (p : Nat) : MarkedRow → Prop
  | [] => True
  | t :: ts => Cell d m p t ∧ Tape d m (p+3) ts

def lf : Marked := (.eol,false)

def lines (rs : List MarkedRow) : MarkedRow := rs.flatMap fun r => r ++ [lf]

/-- The four exact physical keyword tags. Whitespace after the keyword
block is independent of the input's line-start flag. -/
structure Keys (d : Dict) (m : Nat → Nat) : Prop where
  registers : m 1500000 = d registers
  ifKey : m 1500003 = d ifKey
  gotoKey : m 1500006 = d gotoKey
  vectors : m 1500009 = d vectors
  registers_ne : d NamedParse.registers ≠ 0
  ifKey_ne : d NamedParse.ifKey ≠ 0
  gotoKey_ne : d NamedParse.gotoKey ≠ 0
  vectors_ne : d NamedParse.vectors ≠ 0

structure ReadyRows (d : Dict) (rs : List MarkedRow) (s : St) : Prop where
  table : Table d (s.regs R.heap) s.mem
  heap : s.regs R.heap ≤ 2655485
  keys : Keys d s.mem
  split : s.mem 524285 = 0
  total : s.mem 524287 = 0
  p : s.regs R.p = 1500012
  cursor : s.regs R.cursor = 1500012 + 3 * (lines rs).length
  room : s.regs R.cursor < 2000000
  tape : Tape d s.mem 1500012 (lines rs)
  stop : s.mem (s.regs R.cursor) = 0

variable {d e : Dict} {m n : Nat → Nat} {p h : Nat} {t : Marked} {ts us : MarkedRow}

theorem Cell.name {x g} (cell : Cell d m p (.name x,g)) : m p = d x ∧ d x ≠ 0 :=
  ⟨cell.code,cell.ok⟩

theorem Cell.positive (cell : Cell d m p t) : 0 < m p := by
  rw [cell.code]
  have ok := cell.ok
  cases h : t.1 <;> rw [h] at ok <;> simp only [known,tag] at ok ⊢ <;> omega

theorem Cell.transport (cell : Cell d m p t) (ext : Extends d e)
    (same : ∀ i, p ≤ i → i < p+3 → n i = m i) : Cell e n p t := by
  obtain ⟨code,gap,data,ok⟩ := cell
  refine ⟨(same p (by omega) (by omega)).trans (code.trans ?_),
    (same _ (by omega) (by omega)).trans gap,
    fun v hit => (same _ (by omega) (by omega)).trans (data _ hit),?_⟩
  · cases h : t.1 <;> rw [h] at ok <;> try rfl
    exact (ext _ ok).symm
  · cases h : t.1 <;> rw [h] at ok <;> try exact ok
    change e _ ≠ 0
    rwa [ext _ ok]

theorem Tape.transport (tape : Tape d m p ts) (ext : Extends d e)
    (same : ∀ i, p ≤ i → i < p + 3 * ts.length → n i = m i) : Tape e n p ts := by
  induction ts generalizing p with
  | nil => trivial
  | cons t ts ih =>
    rw [List.length_cons] at same
    exact ⟨tape.1.transport ext (fun i lo hi => same i lo (by omega)),
      ih tape.2 fun i lo hi => same i (by omega) (by omega)⟩

theorem Tape.frame (tape : Tape d m p ts)
    (same : ∀ i, p ≤ i → i < p + 3 * ts.length → n i = m i) : Tape d n p ts :=
  tape.transport (.refl _) same

theorem Tape.append_iff : Tape d m p (ts ++ us) ↔
    Tape d m p ts ∧ Tape d m (p + 3 * ts.length) us := by
  induction ts generalizing p with
  | nil => simp [Tape]
  | cons t ts ih =>
    rw [List.cons_append,Tape,Tape,ih,List.length_cons,and_assoc]
    rw [show p+3 + 3*ts.length = p + 3*(ts.length + 1) by omega]

theorem Tape.append (pre : Tape d m p ts) (post : Tape d m (p + 3*ts.length) us) :
    Tape d m p (ts ++ us) := Tape.append_iff.mpr ⟨pre,post⟩

theorem Keys.transport (keys : Keys d m) (ext : Extends d e)
    (same : ∀ i, 1500000 ≤ i → i < 1500012 → n i = m i) : Keys e n := by
  have r := ext _ keys.registers_ne
  have i := ext _ keys.ifKey_ne
  have g := ext _ keys.gotoKey_ne
  have v := ext _ keys.vectors_ne
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [same _ (by decide) (by decide),r,keys.registers]
  · rw [same _ (by decide) (by decide),i,keys.ifKey]
  · rw [same _ (by decide) (by decide),g,keys.gotoKey]
  · rw [same _ (by decide) (by decide),v,keys.vectors]
  · rw [r]; exact keys.registers_ne
  · rw [i]; exact keys.ifKey_ne
  · rw [g]; exact keys.gotoKey_ne
  · rw [v]; exact keys.vectors_ne

theorem Table.frame (tab : Table d h m) (same : ∀ i, 2000000 ≤ i → i < h → n i = m i) :
    Table d h n := by
  refine {tab with clear := ?_}
  intro x hit
  obtain ⟨lo,hi⟩ := tab.bounds x hit
  rw [same _ (by omega) (by omega),same _ (by omega) (by omega)]
  exact tab.clear _ hit

end FormLang.Stage2.RegisterGuest
