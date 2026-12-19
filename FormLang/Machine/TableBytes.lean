import FormLang.Machine.LoadedText
import FormLang.Machine.ProcRAM

namespace FormLang.Machine.TableBytes
open BootPages BootEntryCode

private theorem loopBound (m : RAM) (b a n : Nat) (g : Nat → Entry)
    (h : m a < 4294967296) (p : ∀ i < n, (g i).1 < 4294967296 ∧ (g i).2 < 4294967296) :
    loop m b g n a < 4294967296 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have q := p n (by omega)
    have r := ih (fun i hi => p i (by omega))
    simp only [loop, store, put]
    (repeat' split) <;> omega

private theorem ite_bound {p : Prop} [Decidable p] {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296) : (if p then x else y) < 4294967296 := by split <;> assumption

private theorem bound (m : RAM) (a : Nat) (z : m a = 0) : init m a < 4294967296 := by
  unfold init
  refine loopBound _ 0x128010 a 1534 large ?_ ?_
  · refine loopBound (BootPages.setup m) 0x12b000 a 1024 leaf ?_ ?_
    · simp only [BootPages.setup, store, put, z]
      repeat' first | apply ite_bound | decide
    · intro i hi
      unfold leaf
      dsimp only
      (repeat' split) <;> simp only <;> omega
  · intro i hi
    simp only [large]
    omega

def bytes (r : Proc.RAM) : RAM := fun a => (r (UInt64.ofNat a)).toNat

def setup (f : Proc.File) (before : RAM) : Proc.RAM := fun addr =>
  let a := addr.toNat
  let b := BootElf.load f before
  if 0x124000 ≤ a ∧ a < 0x12d000 then
    UInt8.ofNat (init (dwords b) (a-a%4) / 256^(a%4))
  else UInt8.ofNat (b a)

variable {f : Proc.File} {before : RAM} {a : Nat}

private theorem atAddr (h : a < 2^64) : bytes (setup f before) a =
    if 0x124000 ≤ a ∧ a < 0x12d000 then
      init (dwords (BootElf.load f before)) (a-a%4) / 256^(a%4) % 256
    else BootElf.load f before a % 256 := by
  have eq : (UInt64.ofNat a).toNat = a := by simp; omega
  simp only [bytes, setup, eq]
  split <;> rfl

theorem outside (f : Proc.File) (before : RAM) (h : a < 2^64)
    (out : a < 0x124000 ∨ 0x12d000 ≤ a) :
    bytes (setup f before) a = BootElf.load f before a % 256 := by
  rw [atAddr h, ite_eq_right (by omega)]

private theorem unpack (x : Nat) (h : x < 4294967296) :
    x%256 + 256*(x/256%256) + 65536*(x/65536%256) + 16777216*(x/16777216%256) = x := by
  omega

theorem tables (elf : BootElf.accept f = true) (before : RAM) :
    LoadedText.Tables (dwords (bytes (setup f before))) (dwords (BootElf.load f before)) := by
  intro a l u e
  have lane (i : Nat) (hi : i < 4) : bytes (setup f before) (a+i) =
      init (dwords (BootElf.load f before)) a / 256^i % 256 := by
    rw [atAddr (by omega), ite_eq_left (by omega), show (a+i)%4 = i by omega, Nat.add_sub_cancel]
  change bytes _ (a+0) + 256 * bytes _ (a+1) + 65536 * bytes _ (a+2) + 16777216 * bytes _ (a+3) = _
  rw [lane 0 (by decide), lane 1 (by decide), lane 2 (by decide), lane 3 (by decide), Nat.pow_zero, Nat.div_one]
  exact unpack _ (bound _ _ (zero elf before a l u e))

theorem bss (elf : BootElf.accept f = true) (before : RAM)
    (lo : 0x123000 ≤ a) (hi : a < 0x1b7008) (out : a < 0x124000 ∨ 0x12d000 ≤ a) :
    bytes (setup f before) a = 0 := by
  rw [outside f before (by omega) out, BootElf.bss elf before lo hi]

theorem fetched (elf : BootElf.accept f = true) (before : RAM) {i : Nat}
    (hi : i < BootElf.textSize f) :
    bytes (setup f before) (0x100000+i) = (Proc.text f).byte (0x100000+i) := by
  have sz := (BootElf.checked elf).2.2.2.1
  rw [outside f before (by omega) (by omega), BootElf.text elf before hi]
  simp [Proc.text, Proc.codeView, hi]

end FormLang.Machine.TableBytes
