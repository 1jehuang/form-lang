import FormLang.Stage2.NativeElfProof

/-! The production Sv39 data mapping. This checks static table contents, not
processor state, TLB coherence, or execution of the boot stub. -/
namespace FormLang.Stage2.NativeMapping
open Backend.Rv64

/-- RAM-backed words only. The entire 4 KiB UART page is excluded. -/
def Mapped (a : Nat) : Prop := a < 0x1000000 ∧ (a < 0x1000 ∨ 0x1200 ≤ a)

private def entry (i : Nat) := pageTables.toList[i]?.getD 0

/-- Accept exactly the production RW leaf flags and a correctly aligned frame. -/
private def leaf (pte size va : Nat) : Option Nat :=
  let frame := pte / 1024 * 4096
  if pte % 1024 = 0xc7 ∧ frame % size = 0 then some (frame + va % size) else none

/-- Walk only the low canonical data gigapage, requiring the exact table
pointers used by the boot image. Other regions (including code) are out of scope. -/
def translate (va : Nat) : Option Nat :=
  if va / 0x40000000 = 1 ∧ entry 1 = pteTable L1 then
    let mid := entry (512 + va / 0x200000 % 512)
    if mid = pteTable L0 then leaf (entry (1024 + va / 4096 % 512)) 4096 va
    else leaf mid 0x200000 va
  else none

-- Reuse the writer proof's private closed form rather than unrolling 575 updates.
open Lean in
local macro "layout%" n:ident : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.NativeElfProof 0 ++ (`FormLang.Stage2.NativeElf ++ n.getId)))

private theorem entry_eq (i : Nat) (hi : i < 1536) : entry i =
    if 513 ≤ i ∧ i < 576 then pteLeafRW (BIG_PA + 0x200000*(i-512)) else
    if 1024 ≤ i ∧ i < 1536 then pteLeafRW
      (if i-1024 = 8 then UART_PA else DATA_PA + 4096*(i-1024)) else
    if 512 = i then pteTable L0 else
    if 2 = i then pteLeafRWX RAM else
    if 1 = i then pteTable L1 else 0 := by
  unfold entry
  rw [layout% tables_list, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi)]
  rw [List.getElem_range]
  rfl

private theorem leaf_bits (p : Nat) : pteLeafRW p = p / 4096 * 1024 + 199 := by
  unfold pteLeafRW
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by decide : 0xc7 < 2^10),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

private theorem leaf_eq (p size va : Nat) (h : p % 4096 = 0) (hs : p % size = 0) :
    leaf (pteLeafRW p) size va = some (p + va % size) := by
  have frame : pteLeafRW p / 1024 * 4096 = p := by rw [leaf_bits]; omega
  have flags : pteLeafRW p % 1024 = 199 := by rw [leaf_bits]; omega
  simp only [leaf, frame, flags, hs, and_self, ite_true]

private theorem small_entry (i : Nat) (hi : i < 512) : entry (1024 + i) =
    pteLeafRW (if i = 8 then UART_PA else DATA_PA + 4096*i) := by
  rw [entry_eq _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

private theorem big_entry (i : Nat) (h : 1 ≤ i) (hi : i < 64) :
    entry (512 + i) = pteLeafRW (BIG_PA + 0x200000*i) := by
  rw [entry_eq _ (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem small_leaf (x : Nat) :
    leaf (pteLeafRW (if x / 4096 = 8 then UART_PA else DATA_PA + 4096*(x / 4096)))
      4096 (0x40000000 + x) = some
      (if x / 4096 = 8 then UART_PA + x % 4096 else DATA_PA + x) := by
  split
  · rw [leaf_eq _ _ _ (by decide) (by decide)]
    apply congrArg some
    omega
  · unfold DATA_PA RAM
    rw [leaf_eq _ _ _ (by omega) (by omega)]
    apply congrArg some <;> omega

/-- Decode the full 128 MiB data window, including the UART override. -/
theorem translate_data {x : Nat} (hx : x < 0x8000000) :
    translate (GP_VA + x) = some
      (if x / 4096 = 8 then UART_PA + x % 4096 else
       if x < 0x200000 then DATA_PA + x else BIG_PA + x) := by
  have root : entry 1 = pteTable L1 := by rw [entry_eq 1 (by decide)]; rfl
  have mid : entry 512 = pteTable L0 := by rw [entry_eq 512 (by decide)]; rfl
  unfold translate GP_VA
  rw [ite_eq_left (And.intro (by omega) root),
    show (0x40000000 + x) / 0x200000 % 512 = x / 0x200000 by omega]
  by_cases small : x < 0x200000
  · simp only [show x / 0x200000 = 0 by omega, Nat.add_zero, mid, ite_true,
      show (0x40000000 + x) / 4096 % 512 = x / 4096 by omega,
      small_entry _ (by omega : x / 4096 < 512), small]
    exact small_leaf x
  · have ne : pteLeafRW (BIG_PA + 0x200000*(x / 0x200000)) ≠ pteTable L0 := by
      rw [leaf_bits, show pteTable L0 = 536873985 by decide]
      omega
    simp only [big_entry _ (by omega : 1 ≤ x / 0x200000) (by omega), ne,
      show x / 4096 ≠ 8 by omega, small, ite_false]
    unfold BIG_PA RAM
    rw [leaf_eq _ _ _ (by omega) (by omega)]
    apply congrArg some <;> omega

theorem translate_byte {a d : Nat} (h : Mapped a) (hd : d < 8) :
    translate (GP_VA + (a*8 + d)) = some (wordPA a + d) := by
  unfold Mapped at h
  rw [translate_data (by omega), ite_eq_right (by omega)]
  unfold wordPA
  split <;> split <;> apply congrArg some <;> omega

theorem translate_word {a : Nat} (h : Mapped a) :
    translate (GP_VA + a*8) = some (wordPA a) := translate_byte h (d := 0) (by decide)

theorem translate_uart {a : Nat} (lo : 0x1000 ≤ a) (hi : a < 0x1200) :
    translate (GP_VA + a*8) = some (UART_PA + (a - 0x1000)*8) := by
  rw [translate_data (by omega), ite_eq_left (by omega)]
  apply congrArg some
  omega

theorem wordPA_injective {a b : Nat} (h : wordPA a = wordPA b) : a = b := by
  unfold wordPA DATA_PA BIG_PA RAM at h
  split at h <;> split at h <;> omega

theorem wordPA_bounds {a : Nat} (h : Mapped a) :
    DATA_PA ≤ wordPA a ∧ wordPA a + 8 ≤ RAM + 0x10000000 := by
  unfold Mapped at h
  unfold wordPA DATA_PA BIG_PA RAM
  split <;> omega

/-- Within the data window, the UART page is exactly the exception to host addressing. -/
theorem translate_word_iff {a : Nat} (h : a < 0x1000000) :
    translate (GP_VA + a*8) = some (wordPA a) ↔ Mapped a := by
  refine ⟨fun eq => ?_, translate_word⟩
  by_cases ram : a < 0x1000 ∨ 0x1200 ≤ a
  · exact ⟨h, ram⟩
  rw [translate_uart (by omega) (by omega), Option.some.injEq] at eq
  unfold UART_PA wordPA DATA_PA BIG_PA RAM at eq
  split at eq <;> omega

theorem wordPA_aligned (a : Nat) : wordPA a % 8 = 0 := by
  unfold wordPA DATA_PA BIG_PA RAM
  split <;> omega

/-- Store footprints of distinct words cannot overlap, even across the page-size change. -/
theorem wordPA_byte_injective {a b i j : Nat} (hi : i < 8) (hj : j < 8)
    (eq : wordPA a + i = wordPA b + j) : a = b ∧ i = j := by
  have ha := wordPA_aligned a
  have hb := wordPA_aligned b
  exact ⟨wordPA_injective (by omega), by omega⟩

end FormLang.Stage2.NativeMapping
