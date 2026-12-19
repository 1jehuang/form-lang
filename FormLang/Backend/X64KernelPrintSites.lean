import FormLang.Backend.X64KernelPrintCost

/-!
# Discharge the kPuts input precondition from the actual linked literal

The independent source checker supplies one row for every reaching definition.
Here the PCs are relative to RX, the pointer is absolute. Decode the positive
RIP-relative LEA and negative CALL used in this image. This local test alone
does not connect the two snippets. X64KernelPrintReach proves that connection
for all four calling bodies, independently checking the proposed rows.
-/
namespace FormLang.Backend.KernelPrint.Site

structure Row where
  definePC : Nat
  usePC : Nat
  ptr : Nat
  bytes : List UInt8

private def le32 (a b c d : UInt8) :=
  a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))

private def textAt (image : ByteArray) (pc count : Nat) :=
  (image.extract (4096+pc) (4096+pc+count)).data.toList

/-- Decode both snippets, rejecting truncated slices, a different frame
slot, a wrong direction or target, or an access outside the text. -/
def argument (image : ByteArray) (definePC usePC : Nat) : Option Nat := do
  guard (definePC + 11 ≤ usePC && usePC + 9 ≤ 0x208cb)
  let [0x48,0x8d,5,a,b,c,d,0x48,0x89,0x45,slot] := textAt image definePC 11 | none
  let [0x48,0x8b,0x7d,src,0xe8,e,f,g,h] := textAt image usePC 9 | none
  guard (slot == src && slot ≥ 128 && slot.toNat % 8 == 0)
  let disp := le32 a b c d
  let rel := le32 e f g h
  guard (disp < 2^31 && 2^31 ≤ rel && usePC + 9 + rel == puts + 2^32)
  return 0x100000 + definePC + 7 + disp

/-- The first 869 bytes of the read-only segment checked by Seal and the
translation validator. No dependence on alignment fill or GNU properties. -/
def ro : Nat := 0x121000
def roEnd : Nat := ro + 869

def data (image : ByteArray) : Memory := fun a =>
  if ro ≤ a ∧ a < roEnd then image.data[0x22000+(a-ro)]? else none

def literalOK (image : ByteArray) (p : Nat) : List UInt8 → Bool
  | [] => data image p == some 0
  | b :: bs => b != 0 && data image p == some b && literalOK image (p+1) bs

def accepts (image : ByteArray) (r : Row) : Bool :=
  admit image && argument image r.definePC r.usePC == some r.ptr &&
  decide (ro ≤ r.ptr ∧ r.ptr + r.bytes.length < roEnd ∧ r.bytes.length ≤ 42) &&
  literalOK image r.ptr r.bytes

private theorem literal {image m} (maps : ∀ a, ro ≤ a → a < roEnd → m a = data image a)
    {p bs} (lo : ro ≤ p) (hi : p + bs.length < roEnd) (ok : literalOK image p bs = true) :
    Literal m p bs := by
  induction bs generalizing p with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hi
    rw [Literal, maps p lo hi]
    exact beq_iff_eq.mp ok
  | cons b bs ih =>
    simp only [List.length_cons] at hi
    simp only [literalOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ok
    exact ⟨(maps p lo (by omega)).trans ok.1.2, ok.1.1, ih (by omega) (by omega) ok.2⟩

/-- The caller supplies neither a string proof nor a numerical pointer bound.
A successful check on the file suffices if its named data is still mapped.
Set DI to the decoded pointer and the return PC to the end of the CALL. -/
theorem checked {image r} (ok : accepts image r = true) (m : Memory)
    (maps : ∀ a, ro ≤ a → a < roEnd → m a = data image a) (s : State) :
    argument image r.definePC r.usePC = some r.ptr ∧ r.bytes.length + 1 ≤ 43 ∧
    Contract image m {s with di := r.ptr, back := r.usePC+9} r.bytes := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨code, arg⟩, lo, hi, size⟩, bytes⟩ := ok
  refine ⟨arg, by omega, linked code _ _ _ ?_ (literal maps lo hi bytes)⟩
  change r.ptr + r.bytes.length + 1 < 2^64
  unfold roEnd ro at hi
  omega

end FormLang.Backend.KernelPrint.Site
