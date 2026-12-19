import FormLang.Machine.ObjectAbi
import FormLang.Isa

namespace FormLang.Machine.ObjNatural
open Isa Proc

def base (gp : Word) (k : Nat) := gp + 8 * UInt64.ofNat k

structure Rel (gp : Word) (N : Nat) (s : MSt) (t : Obj.State) : Prop where
  regs : ∀ i, (t.r i).toNat = s.regs i
  cells : ∀ i < N, (readLE t.mem (base gp i) 8).toNat = s.mem i

def Safe (N : Nat) (s : MSt) : Basic → Prop
  | .li _ n => n < 2^64
  | .add _ a b => s.regs a + s.regs b < 2^64
  | .ld _ a | .st a _ => s.regs a < N
  | .ldw w _ a | .stw w a _ => s.regs a / 8 < N ∧ s.regs a % 8 + w.bytes ≤ 8
  | _ => True

variable {gp : Word} {N : Nat} {s : MSt} {t : Obj.State}

theorem Rel.set (r : Rel gp N s t) (d n : Nat) (v : Word) (h : v.toNat = n) :
    Rel gp N {s with regs := upd s.regs d n} (t.set d v) := by
  refine ⟨fun i => ?_, r.cells⟩
  simp only [Obj.State.set, Obj.put, upd]
  split <;> simp [h, r.regs]

theorem Rel.addr (r : Rel gp N s t) (a : Nat) :
    t.addr gp a true = base gp (s.regs a) := by
  simp [Obj.State.addr, base, ← r.regs, UInt64.mul_comm]

theorem Rel.byteAddr (r : Rel gp N s t) (a : Nat) :
    t.addr gp a false = base gp (s.regs a / 8) + UInt64.ofNat (s.regs a % 8) := by
  simp only [Obj.State.addr, Bool.false_eq_true, ite_false, base, UInt64.add_assoc]
  change gp + t.r a = gp + (UInt64.ofNat 8 * _ + _)
  rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, Nat.div_add_mod, ← r.regs]
  simp

private theorem combine (x : UInt8) (y : Word) :
    x.toUInt64 ||| (y <<< 8) = x.toUInt64 + 256 * y := by
  apply UInt64.toBitVec_inj.mp
  change (x.toBitVec.setWidth 64 ||| (y.toBitVec <<< (8 : Nat))) =
    x.toBitVec.setWidth 64 + 256 * y.toBitVec
  rw [BitVec.mul_comm, show (256 : BitVec 64) = BitVec.twoPow 64 8 by rfl,
    ← BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_eq_or_of_and_eq_zero]
  ext i hi
  by_cases h : i < 8 <;> simp [BitVec.getElem_setWidth, h, show (8 ≤ i) = ¬ i < 8 by simp]

private theorem digit (m : RAM) (a : Word) (n : Nat) (hn : n < 8) :
    (readLE m a (n+1)).toNat = (m a).toNat + 256 * (readLE m (a+1) n).toNat ∧
    (readLE m a (n+1)).toNat < 256^(n+1) := by
  have bound : (readLE m (a+1) n).toNat < 256^n := by
    cases n with
    | zero => simp [readLE]
    | succ n => exact (digit m (a+1) n (by omega)).2
  have cap : 256^(n+1) ≤ 2^64 := Nat.pow_le_pow_right (by decide : 0 < 256) hn
  rw [readLE, combine, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64]
  rw [Nat.pow_succ] at cap ⊢
  simp only [UInt64.reduceToNat]
  have hx := (m a).toNat_lt
  omega

private theorem splitRead (m : RAM) (a : Word) (i j : Nat) (h : i+j ≤ 8) :
    (readLE m a (i+j)).toNat = (readLE m a i).toNat + 256^i *
      (readLE m (a + UInt64.ofNat i) j).toNat := by
  induction i generalizing a with
  | zero => simp [readLE]
  | succ i ih =>
    rw [Nat.succ_add, (digit _ _ _ (by omega)).1, (digit m a i (by omega)).1,
      ih _ (by omega), Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc,
      ← Nat.pow_succ', Nat.add_comm i 1, UInt64.ofNat_add, ← UInt64.add_assoc]
    rw [Nat.add_comm 1 i]
    rfl

private theorem bound (m : RAM) (a : Word) (n : Nat) (h : n ≤ 8) :
    (readLE m a n).toNat < 256^n := by
  cases n with
  | zero => simp [readLE]
  | succ n => exact (digit m a n h).2

private theorem parts (m : RAM) (a : Word) (i j : Nat) (h : i+j ≤ 8) :
    (readLE m a 8).toNat = (readLE m a i).toNat + 256^i *
      ((readLE m (a + UInt64.ofNat i) j).toNat + 256^j *
      (readLE m (a + UInt64.ofNat i + UInt64.ofNat j) (8-(i+j))).toNat) := by
  rw [← splitRead _ _ j _ (by omega), ← splitRead _ _ i _ (by omega),
    show i + (j + (8-(i+j))) = 8 by omega]

theorem narrowRead (m : RAM) (a : Word) (i j : Nat) (h : i+j ≤ 8) :
    (readLE m (a + UInt64.ofNat i) j).toNat = getB (readLE m a 8).toNat i j := by
  rw [getB, parts m a i j h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (bound _ _ _ (by omega)), Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (bound _ _ _ (by omega))]

private theorem apart (a : Word) {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (hne : i ≠ j) : a + UInt64.ofNat i ≠ a + UInt64.ofNat j := by
  intro e
  have same := congrArg (fun x : Word => x - a) e
  simp only [UInt64.add_comm a, UInt64.add_sub_cancel] at same
  have eq := congrArg UInt64.toNat same
  change i % 2^64 = j % 2^64 at eq
  omega

private theorem low (m : RAM) (a v : Word) (w : SW) :
    (readLE (writeLE m a v w.bytes) a w.bytes).toNat = v.toNat % 256^w.bytes := by
  cases w with
  | b1 => rw [show SW.b1.bytes = Width.b.bytes from rfl, read_write]; rfl
  | b2 => rw [show SW.b2.bytes = Width.half.bytes from rfl, read_write]; rfl
  | b4 => rw [show SW.b4.bytes = Width.d.bytes from rfl, read_write]; rfl

theorem narrowWrite (m : RAM) (a v : Word) (i : Nat) (w : SW) (h : i+w.bytes ≤ 8) :
    (readLE (writeLE m (a + UInt64.ofNat i) v w.bytes) a 8).toNat =
      putB (readLE m a 8).toNat i w.bytes v.toNat := by
  rw [putB, ← narrowRead m a i w.bytes h, parts _ a i w.bytes h, parts m a i w.bytes h,
    low, read_write_away _ _ _ a _ i, read_write_away]
  · simp only [Nat.mul_add, Nat.mul_comm _ (256^i)]
    omega
  all_goals
    intro x hx y hy
    simp only [UInt64.add_assoc, ← UInt64.ofNat_add]
    apply apart <;> omega

theorem Rel.store (r : Rel gp N s t) (cap : N ≤ 2^61) (k i j : Nat) (v : Word)
    (hk : k < N) (h : i+j ≤ 8) :
    let m := writeLE t.mem (base gp k + UInt64.ofNat i) v j
    Rel gp N {s with mem := upd s.mem k (readLE m (base gp k) 8).toNat} {t with mem := m} := by
  refine ⟨r.regs, fun l hl => ?_⟩
  simp only [upd]
  split
  · subst l; rfl
  · rw [read_write_away, r.cells l hl]
    intro x hx y hy
    unfold base
    change gp + UInt64.ofNat 8 * _ + _ + _ ≠ gp + UInt64.ofNat 8 * _ + _
    simp only [UInt64.add_assoc, ← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    apply apart <;> omega

/-- One-step natural ISA refinement. The guest base may wrap, but distinct
cells in the bounded guest region cannot overlap. -/
theorem simulate (r : Rel gp N s t) (cap : N ≤ 2^61) (b : Basic) (h : Safe N s b) :
    Rel gp N (execB b s) (Obj.basic gp t b) := by
  cases b <;> simp only [Safe] at h <;> simp only [execB, Obj.basic]
  case fence => exact r
  case li d n => apply r.set; exact Nat.mod_eq_of_lt h
  case add => apply r.set; rw [UInt64.toNat_add, r.regs, r.regs, Nat.mod_eq_of_lt h]
  case sub d a b =>
    apply r.set
    split
    next e =>
      rw [UInt64.lt_iff_toNat_lt, r.regs, r.regs] at e
      exact (Nat.sub_eq_zero_of_le (Nat.le_of_lt e)).symm
    next e => rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.lt_iff_toNat_lt] at e; rw [UInt64.le_iff_toNat_le]; omega), r.regs, r.regs]
  case ld d a => rw [r.addr]; exact r.set _ _ _ (r.cells _ h)
  case ldw w d a =>
    rw [r.byteAddr]
    apply r.set
    rw [narrowRead _ _ _ _ h.2, r.cells _ h.1]
  case st a b =>
    rw [r.addr]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, read_write_q, r.regs] using
      r.store cap _ 0 8 (t.r b) h (by decide)
  case stw w a b =>
    rw [r.byteAddr]
    simpa only [narrowWrite _ _ _ _ w h.2, r.cells _ h.1, r.regs] using
      r.store cap _ _ _ (t.r b) h.1 h.2

end FormLang.Machine.ObjNatural
