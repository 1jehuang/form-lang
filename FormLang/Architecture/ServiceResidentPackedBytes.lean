import FormLang.Backend.X64ResetLow

/-! Sequential byte stores on the existing packed XSt memory. No initial
word bound, alignment of the byte range, or byte-per-word view is required.
These are physical memory updates, not instruction or translation steps. -/
namespace FormLang.Architecture.ServiceResidentPacked
open Backend.X64 Isa
open Scrub.Low (byte)

/-! A byte replacement leaves the digits below its offset and the quotient
above it intact. Reason about those slices once, rather than enumerating
pairs of offsets in a qword. -/
private theorem putB_low (w o v : Nat) : putB w o 1 v % 256^o = w % 256^o := by
  rw [putB, Nat.add_mul_mod_self_right, Nat.mul_comm (getB w o 1)]
  exact Nat.sub_mul_mod (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _))
    (Nat.mul_div_le w _))

private theorem putB_div (w o v : Nat) :
    putB w o 1 v / 256^o = 256 * (w / 256^o / 256) + v % 256 := by
  rw [putB, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
    Nat.mul_comm (getB w o 1), Nat.sub_mul_div, getB, Nat.pow_one,
    Nat.sub_eq_of_eq_add' (Nat.mod_add_div (w / 256^o) 256).symm]

theorem getB_putB (w o v : Nat) : getB (putB w o 1 v) o 1 = v % 256 := by
  rw [getB, putB_div, Nat.pow_one, Nat.mul_add_mod_self_left, Nat.mod_mod]

theorem getB_putB_ne (w o v d : Nat) (ne : d ≠ o) :
    getB (putB w o 1 v) d 1 = getB w d 1 := by
  rw [getB, getB, Nat.pow_one]
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have dvd : 256^d * 256 ∣ 256^o := by
      rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow _ lt
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd _ dvd, putB_low,
      Nat.mod_mod_of_dvd _ dvd, Nat.mod_mul_right_div_self]
  · have high : putB w o 1 v / 256^(o+1) = w / 256^(o+1) := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, putB_div,
        Nat.mul_add_div (by decide : 0 < 256), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),
        Nat.add_zero]
    obtain ⟨k, eq⟩ := Nat.pow_dvd_pow 256 gt
    rw [eq, ← Nat.div_div_eq_div_mul, high, Nat.div_div_eq_div_mul]

/-- Replace just the byte at physical address `p` in the covering qword. -/
def store (x : XSt) (p : Nat) (v : UInt8) : XSt :=
  x.setM (cell p) (putB (x.m.mem (cell p)) (p % 8) 1 v.toNat)

theorem store_frame (x : XSt) (p : Nat) (v : UInt8) (a : Nat) (away : a ≠ cell p) :
    (store x p v).m.mem a = x.m.mem a := by
  simp [store, X86.upd, away]

theorem byte_store (x : XSt) (p : Nat) (v : UInt8) : byte (store x p v) p = v.toNat := by
  simp only [byte, store, setM_mem, X86.upd, ite_true, getB_putB]
  exact Nat.mod_eq_of_lt v.toNat_lt_size

/-- In particular, this applies when `q` and `p` share a cell. -/
theorem byte_store_ne (x : XSt) (p : Nat) (v : UInt8) (q : Nat) (ne : q ≠ p) :
    byte (store x p v) q = byte x q := by
  rw [byte, byte]
  by_cases eq : cell q = cell p
  · rw [eq, store, setM_mem, X86.upd, ite_eq_left rfl]
    exact getB_putB_ne _ _ _ _ (by unfold cell at eq; omega)
  · rw [store_frame _ _ _ _ eq]

/-- Store in address order. In particular, each store sees all earlier
changes to the same cell. -/
def write (x : XSt) (p : Nat) : List UInt8 → XSt
  | [] => x
  | b :: bs => write (store x p b) (p+1) bs

theorem write_append (x : XSt) (p : Nat) (bs cs : List UInt8) :
    write x p (bs ++ cs) = write (write x p bs) (p + bs.length) cs := by
  induction bs generalizing x p with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, List.length_cons, write, write, ih,
      show p + 1 + bs.length = p + (bs.length + 1) by omega]

/-- Restoring just the memory restores the entire input state. -/
theorem write_state (x : XSt) (p : Nat) (bs : List UInt8) :
    let y := write x p bs
    { y with m := { y.m with mem := x.m.mem } } = x := by
  induction bs generalizing x p with
  | nil => rfl
  | cons b bs ih =>
    exact congrArg (fun y : XSt => { y with m := { y.m with mem := x.m.mem } })
      (ih (store x p b) (p+1))

theorem write_regs (x : XSt) (p : Nat) (bs : List UInt8) (q : Nat) :
    (write x p bs).r q = x.r q := by
  have regs := congrArg (fun y : XSt => y.r q) (write_state x p bs)
  exact regs

theorem write_word (x : XSt) (p : Nat) (bs : List UInt8) (a : Nat) (hw : x.m.mem a < W) :
    (write x p bs).m.mem a < W := by
  induction bs generalizing x p with
  | nil => exact hw
  | cons b bs ih =>
    rw [write]; apply ih
    rw [store, setM_mem, X86.upd]
    split
    · subst a; exact putB_lt hw (by omega)
    · exact hw

/-- Only covering qwords may have changed. -/
theorem write_frame (x : XSt) (p : Nat) (bs : List UInt8) (a : Nat)
    (away : ∀ q, p ≤ q → q < p + bs.length → a ≠ cell q) :
    (write x p bs).m.mem a = x.m.mem a := by
  induction bs generalizing x p with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons] at away
    rw [write, ih _ _ (fun q lo hi => away q (by omega) (by omega)),
      store_frame _ _ _ _ (away p (by omega) (by omega))]

/-- Byte-precise even at the unaligned ends of the interval. -/
theorem byte_write_frame (x : XSt) (p : Nat) (bs : List UInt8) (q : Nat)
    (away : q < p ∨ p + bs.length ≤ q) : byte (write x p bs) q = byte x q := by
  induction bs generalizing x p with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons] at away
    rw [write, ih _ _ (by omega), byte_store_ne _ _ _ _ (by omega)]

theorem byte_write (x : XSt) (p : Nat) (bs : List UInt8) (d : Nat) (hd : d < bs.length) :
    byte (write x p bs) (p+d) = bs[d].toNat := by
  induction bs generalizing x p d with
  | nil => simp at hd
  | cons b bs ih =>
    rw [write]
    cases d with
    | zero =>
      exact (byte_write_frame (store x p b) (p+1) bs p (.inl (Nat.lt_succ_self p))).trans
        (byte_store x p b)
    | succ d =>
      rw [show p + d.succ = p + 1 + d by omega]
      exact ih _ _ d (Nat.lt_of_succ_lt_succ hd)

end FormLang.Architecture.ServiceResidentPacked
