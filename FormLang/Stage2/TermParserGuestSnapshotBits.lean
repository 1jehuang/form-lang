import FormLang.Stage2.TermParserGuestEntry

/-!
# `unpack`: from one checked cell to four little-endian bytes

The `read_bit` loop keeps a 32-bit remainder in `val`. Its high bit
moves into `ch` before the word-sized doubling. The four bytes are
produced high first but stored at descending addresses.
-/
namespace FormLang.Stage2.TermParserGuest.Snap
open SelfHost SelfHost.Stage1 TermQuote

variable {s t u : St} {a : Nat} {xs ys : List Nat}

/-- Each loop writes above all earlier snapshots, input and lexer data. -/
structure Block (s t : St) (a : Nat) (xs : List Nat) : Prop where
  globals : t.regs R.globals = s.regs R.globals
  budget : t.regs R.budget = s.regs R.budget
  frame : ∀ k, k < a → t.mem k = s.mem k
  data : At t.mem a xs

theorem Block.append (first : Block s t a xs) (next : Block t u (a + xs.length) ys) :
    Block s u a (xs ++ ys) := by
  refine ⟨next.globals.trans first.globals,next.budget.trans first.budget,
    fun k lo => (next.frame k (by omega)).trans (first.frame k lo),At_append.mpr ⟨?_,next.data⟩⟩
  exact At_frame first.data fun k _ hi => next.frame k hi

private structure Control (s t : St) : Prop where
  pc : t.regs R.pc = s.regs R.pc
  start : t.regs R.start = s.regs R.start
  base : t.regs R.base = s.regs R.base
  globals : t.regs R.globals = s.regs R.globals
  budget : t.regs R.budget = s.regs R.budget

private theorem Control.trans (l : Control s t) (r : Control t u) : Control s u :=
  ⟨r.pc.trans l.pc,r.start.trans l.start,r.base.trans l.base,
    r.globals.trans l.globals,r.budget.trans l.budget⟩

private structure Shift (s t : St) (n : Nat) : Prop extends Control s t where
  slot : t.regs R.slot = s.regs R.slot
  mem : t.mem = s.mem
  fits : t.regs R.val < 2^32
  value : 2^32 * t.regs R.ch + t.regs R.val = (2^32 * s.regs R.ch + s.regs R.val) * 2^n

private def shifted (s : St) :=
  setReg (setReg s R.val ((s.regs R.val + s.regs R.val) % 2^64)) R.key (s.regs R.key - 1)

private theorem double (s : St) : Run B.next_bit s (B.next_bit.drop 2) (shifted s) :=
  .assign (.assign .refl)

/-- Keep the subtrahend symbolic here: the natural subtraction in the
named semantics cancels exactly because the high branch just checked it. -/
private theorem subtract (s : St) (k : Fin (2^64)) (le : k.val ≤ s.regs R.val) :
    ∃ t, Run (.scalar (.assign R.val (.bin (.reg R.val) .sub (.lit k))) ::
      B.read_bit.drop 3) s B.next_bit t ∧ Control s t ∧ t.regs R.slot = s.regs R.slot ∧
      t.mem = s.mem ∧ t.regs R.key = s.regs R.key ∧ t.regs R.val + k.val = s.regs R.val ∧
      t.regs R.ch = s.regs R.ch + 1 :=
  ⟨setReg (setReg s R.val (s.regs R.val - k.val)) R.ch (s.regs R.ch + 1),
    .assign (.assign (.label .refl)),⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,Nat.sub_add_cancel le,rfl⟩

private theorem highBit (fit : s.regs R.val < 2^32) :
    ∃ t, Run B.read_bit s B.next_bit t ∧ Control s t ∧ t.regs R.slot = s.regs R.slot ∧
      t.mem = s.mem ∧ t.regs R.key = s.regs R.key ∧ t.regs R.val < 2^31 ∧
      2^32 * t.regs R.ch + (t.regs R.val + t.regs R.val) = (2^32 * s.regs R.ch + s.regs R.val)*2 := by
  let a := setReg s R.ch (s.regs R.ch + s.regs R.ch)
  by_cases lt : s.regs R.val < 2147483648
  · refine ⟨a,.assign (.yes (decide_eq_true lt) .refl),⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,lt,?_⟩
    change 2^32 * (s.regs R.ch + s.regs R.ch) + (s.regs R.val + s.regs R.val) = _
    omega
  · have head : Run B.read_bit s (B.read_bit.drop 2) a :=
      .assign (.no (decide_eq_false lt) .refl)
    obtain ⟨t,run,ctl,slot,mem,key,val,ch⟩ := subtract a 2147483648 (Nat.le_of_not_lt lt)
    have rest : t.regs R.val + 2147483648 = s.regs R.val := val
    have one : t.regs R.ch = s.regs R.ch + s.regs R.ch + 1 := ch
    refine ⟨t,head.trans run,⟨ctl.pc,ctl.start,ctl.base,ctl.globals,ctl.budget⟩,
      slot,mem,key,?_,?_⟩ <;> omega

private theorem bit (fit : s.regs R.val < 2^32) :
    ∃ t, Run B.read_bit s (B.next_bit.drop 2) t ∧ Shift s t 1 ∧ t.regs R.key = s.regs R.key - 1 := by
  obtain ⟨t,run,ctl,slot,mem,key,lt,value⟩ := highBit fit
  have val : (shifted t).regs R.val = t.regs R.val + t.regs R.val :=
    Nat.mod_eq_of_lt (by change t.regs R.val + t.regs R.val < 2^64; omega)
  refine ⟨_,run.trans (double t),⟨⟨ctl.pc,ctl.start,ctl.base,ctl.globals,ctl.budget⟩,
    slot,mem,?_,?_⟩,congrArg (· - 1) key⟩
  · rw [val]; omega
  · rw [val]; exact value

private theorem bits {n : Nat} (fit : s.regs R.val < 2^32) (key : s.regs R.key = n+1) :
    ∃ t, Run B.read_bit s (B.next_bit.drop 3) t ∧ Shift s t (n+1) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨t,run,h,k⟩ := bit fit
    have stop : ¬ t.regs R.key ≠ 0 := by omega
    exact ⟨t,run.trans (.no (decide_eq_false stop) .refl),h⟩
  | succ n ih =>
    obtain ⟨t,run,h,k⟩ := bit fit
    have more : t.regs R.key ≠ 0 := by omega
    obtain ⟨u,tail,g⟩ := ih h.fits (by omega)
    refine ⟨u,run.trans (.yes (decide_eq_true more) tail),h.toControl.trans g.toControl,
      g.slot.trans h.slot,g.mem.trans h.mem,g.fits,?_⟩
    rw [g.value,h.value,Nat.mul_assoc,show 2^(n+1+1) = 2 * 2^(n+1) from Nat.pow_succ']

private def nextOctet : Nat → Cursor
  | 0 => B.next_bit.drop 5
  | _+1 => B.octet

private structure Byte (s t : St) (n : Nat) : Prop extends Control s t where
  slot : t.regs R.slot = t.regs R.base + n
  mem : t.mem = Isa.upd s.mem (s.regs R.base+n) (t.regs R.ch)
  fits : t.regs R.val < 2^32
  value : 2^32 * t.regs R.ch + t.regs R.val = s.regs R.val * 256

private theorem octet {n : Nat} (fit : s.regs R.val < 2^32)
    (slot : s.regs R.slot = s.regs R.base + n + 1) :
    ∃ t, Run B.octet s (nextOctet n) t ∧ Byte s t n := by
  let a := setReg (setReg (setReg s R.slot (s.regs R.slot-1)) R.ch 0) R.key 8
  have init : Run B.octet s B.read_bit a := .assign (.assign (.assign (.label .refl)))
  obtain ⟨t,run,h⟩ := bits (s := a) (n := 7) fit rfl
  have b : t.regs R.base = s.regs R.base := h.base
  have pos : t.regs R.slot = s.regs R.base + n := by
    have eq : t.regs R.slot = s.regs R.slot - 1 := h.slot
    omega
  let u := store t (t.regs R.slot) (t.regs R.ch)
  refine ⟨u,init.trans (run.trans (.store ?_)),⟨h.pc,h.start,b,h.globals,h.budget⟩,
    pos.trans (congrArg (· + n) b.symm),?_,h.fits,?_⟩
  · cases n with
    | zero => exact .no (decide_eq_false (show ¬ t.regs R.slot ≠ t.regs R.base by omega)) .refl
    | succ n => exact .yes (decide_eq_true (show t.regs R.slot ≠ t.regs R.base by omega)) .refl
  · change Isa.upd t.mem (t.regs R.slot) (t.regs R.ch) = _
    rw [h.mem,pos]; rfl
  · have eq : 2^32 * t.regs R.ch + t.regs R.val = (0 + s.regs R.val) * 256 := h.value
    rw [Nat.zero_add] at eq
    exact eq

private theorem bytes_eq {v w x y z a b c d : Nat} (fit : v < 2^32)
    (wlt : w < 2^32) (e3 : 2^32*d+w = v*256)
    (xlt : x < 2^32) (e2 : 2^32*c+x = w*256)
    (ylt : y < 2^32) (e1 : 2^32*b+y = x*256)
    (zlt : z < 2^32) (e0 : 2^32*a+z = y*256) :
    unpackWord v = [a,b,c,d] := by
  rw [unpackWord_eq fit]
  have hi : d = v / 16777216 % 256 := by omega
  have mid : c = v / 65536 % 256 := by clear hi; omega
  have lo : b = v / 256 % 256 := by clear hi mid; omega
  have last : a = v % 256 := by clear hi mid lo; omega
  rw [hi,mid,lo,last]

private theorem descending {a b c d : Nat} (p : Nat) (m : Mem) :
    let out := Isa.upd (Isa.upd (Isa.upd (Isa.upd m (p+3) d) (p+2) c) (p+1) b) p a
    (∀ k, k < p → out k = m k) ∧ At out p [a,b,c,d] := by
  constructor
  · intro k lo
    simp only [upd_apply,ite_eq_right (show k ≠ p by omega),ite_eq_right (show k ≠ p+1 by omega),
      ite_eq_right (show k ≠ p+2 by omega),ite_eq_right (show k ≠ p+3 by omega)]
  · simp [At_cons,Nat.add_assoc]

/-- The actual four octet iterations, including the stores and the last
loop test. Stop before advancing `base` to the next word's destination. -/
theorem word (fit : s.regs R.val < 2^32) (slot : s.regs R.slot = s.regs R.base + 4) :
    ∃ t, Run B.octet s (B.next_bit.drop 5) t ∧
      Block s t (s.regs R.base) (unpackWord (s.regs R.val)) ∧
      t.regs R.pc = s.regs R.pc ∧ t.regs R.start = s.regs R.start ∧ t.regs R.base = s.regs R.base := by
  obtain ⟨v,r3,h3⟩ := octet (n := 3) fit slot
  obtain ⟨w,r2,h2⟩ := octet (n := 2) h3.fits h3.slot
  obtain ⟨x,r1,h1⟩ := octet (n := 1) h2.fits h2.slot
  obtain ⟨y,r0,h0⟩ := octet (n := 0) h1.fits h1.slot
  have keep := ((h3.toControl.trans h2.toControl).trans h1.toControl).trans h0.toControl
  have eq := bytes_eq fit h3.fits h3.value h2.fits h2.value h1.fits h1.value h0.fits h0.value
  refine ⟨y,r3.trans (r2.trans (r1.trans r0)),?_,keep.pc,keep.start,keep.base⟩
  rw [eq]
  refine ⟨keep.globals,keep.budget,?_,?_⟩
  · rw [h0.mem,h1.mem,h2.mem,h3.mem,h1.base,h2.base,h3.base]
    exact (descending _ _).1
  · rw [h0.mem,h1.mem,h2.mem,h3.mem,h1.base,h2.base,h3.base]
    exact (descending _ _).2

end FormLang.Stage2.TermParserGuest.Snap
