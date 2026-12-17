import FormLang.Stage2.HostPortPrintReserve

/-! The prefix already written by STOSB. `slot` is just a convenient
name for the *physical* byte obtained by the checked write translation.
The frame is exact even for a sparse or non-monotone physical stack. -/
namespace FormLang.Stage2.HostPort.Print
open Hardware MemoryAccess

/-- The observable bytes from the buffer, each via a one-byte load. -/
def Data (env : Env) (m : Ram) (base : Nat) (data : List Nat) :=
  ∀ i (hi : i < data.length), MemoryAccess.load env m (base+i) 1 = .ok data[i]

structure Filled (w : Window) (data : List Nat) (i : Nat) (before after : Ram) : Prop where
  progress : i ≤ data.length
  bytes : ∀ j (hj : j < i), (after (slot w data.length j)).toNat = data[j]'(by omega)
  frame : ∀ p, (∀ j, j < i → p ≠ slot w data.length j) → after p = before p

def put (w : Window) (n i : Nat) (m : Ram) (v : Nat) : Ram :=
  fun p => if p = slot w n i then UInt8.ofNat v else m p

variable {w : Window} {i n : Nat} {data : List Nat} {m u : Ram}

theorem store_byte (m : Ram) (deep : Deep w n) (hi : i < n) (v : Nat) :
    MemoryAccess.store w.env m (buffer w n+i) 1 v = .ok (put w n i m v) := by
  have wr := deep.write (a := buffer w n+i) (Nat.le_add_right _ _) (inside deep hi)
  rw [MemoryAccess.store,resolve,wr]; rfl

theorem Filled.next (h : Filled w data i m u) (deep : Deep w data.length)
    (hi : i < data.length) (octet : data[i] < 256) :
    Filled w data (i+1) m (put w data.length i u data[i]) := by
  refine ⟨hi,?_,?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with earlier|rfl
    · have diff : slot w data.length j ≠ slot w data.length i := by
        intro eq
        have same := deep.inj (Nat.le_add_right _ _) (inside deep (Nat.lt_trans earlier hi))
          (Nat.le_add_right _ _) (inside deep hi) eq
        omega
      rw [put,ite_eq_right diff]; exact h.bytes _ earlier
    · rw [put,ite_eq_left rfl]; exact Nat.mod_eq_of_lt octet
  · intro p outside
    rw [put,ite_eq_right (outside i (by omega))]
    exact h.frame p (fun j hj => outside _ (by omega))

theorem Filled.mapped {vals : Nat → Nat} (h : Filled w data i m u) (deep : Deep w data.length)
    (before : Mapped w m vals) : Mapped w u vals := by
  intro k hk
  rw [← before _ hk]
  apply word_eq
  intro p hp
  apply h.frame
  intro j hj eq
  subst p
  have limit := h.progress
  exact deep.off (Nat.le_add_right _ _) (inside deep (show j < data.length by omega)) k hk hp

theorem Filled.saved (h : Filled w data i m u) (deep : Deep w data.length) (p : Nat)
    (outside : ¬Private w p) : u p = m p := by
  apply h.frame
  intro j hj eq
  subst p
  have limit := h.progress
  exact outside (deep.deep (Nat.le_add_right _ _) (inside deep (show j < data.length by omega)))

theorem Filled.read (h : Filled w data data.length m u) (deep : Deep w data.length) :
    Data w.env u (buffer w data.length) data := by
  intro j hj
  have rd := deep.read (a := buffer w data.length+j) (Nat.le_add_right _ _) (inside deep hj)
  rw [MemoryAccess.load,resolve,rd]
  change Except.ok ((u (slot w data.length j)).toNat + 256*0) = _
  rw [h.bytes j hj,Nat.mul_zero,Nat.add_zero]

end FormLang.Stage2.HostPort.Print
