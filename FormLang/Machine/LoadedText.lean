import FormLang.Machine.BootEntryCode
import FormLang.Machine.Sites

namespace FormLang.Machine.LoadedText
open BootPages BootEntryCode

variable {m r : RAM}

def Tables (r m : RAM) := ∀ a, 0x124000 ≤ a → a < 0x12d000 → a%4 = 0 → r a = init m a

private theorem same (h : Tables r m) (a : Nat) (l : 0x124000 ≤ a)
    (u : a+4 < 0x12d000) (e : a%4 = 0) : read r a = read (init m) a := by
  unfold BootPages.read
  rw [h a l (by omega) e, h (a+4) (by omega) u (by omega)]

private theorem fixed (m : RAM) (a : Nat) (u : a+8 ≤ 0x128010) :
    base (read (init m) a) = base (read (setup m) a) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]

private theorem dirFrame (h : Tables r m) (a v : Nat)
    (ha : a = 0x126000 ∨ a = 0x126008 ∨ a = 0x128000 ∨ a = 0x128008) :
    directory r (read (init m) a) v = directory (init m) (read (init m) a) v := by
  have b : base (read (init m) a) = 0x12b000 ∨ base (read (init m) a) = 0x12c000 := by
    rw [fixed _ _ (by omega)]
    rcases ha with rfl|rfl|rfl|rfl <;> simp [base, BootPages.read, setup, store, put]
  unfold directory
  rw [same h _ (by omega) (by omega) (by omega)]

theorem walkFrame (h : Tables r m) (a : Nat) (ha : a < 4194304) :
    walk r a = walk (init m) a ∧ walk r (direct+a) = walk (init m) (direct+a) := by
  have b₁ : base (read (init m) 0x124000) = 0x125000 := by
    rw [fixed _ _ (by decide)]; simp [base, BootPages.read, setup, store, put]
  have b₂ : base (read (init m) 0x125000) = 0x126000 := by
    rw [fixed _ _ (by decide)]; simp [base, BootPages.read, setup, store, put]
  have b₃ : base (read (init m) 0x124800) = 0x127000 := by
    rw [fixed _ _ (by decide)]; simp [base, BootPages.read, setup, store, put]
  have b₄ : base (read (init m) 0x127000) = 0x128000 := by
    rw [fixed _ _ (by decide)]; simp [base, BootPages.read, setup, store, put]
  unfold direct
  constructor <;> simp [walk, show a/549755813888%512 = 0 by omega, show a/1073741824%512 = 0 by omega, show (18446603336221196288+a)/549755813888%512 = 256 by omega, show (18446603336221196288+a)/1073741824%512 = 0 by omega] <;>
    rw [same h _ (by omega) (by omega) (by omega)] <;> simp only [b₁,b₃] <;> rw [
        same h _ (by omega) (by omega) (by omega)] <;> simp only [b₂,b₄] <;> rw [
        same h _ (by omega) (by omega) (by omega), dirFrame h _ _ (by omega)]

variable {f : Array UInt8} {before : RAM}

/-- Static boot translations only. The byte view is the ELF load, not an
arbitrary byte store inferred from agreement on page-table dwords. -/
def AtByte (f : Array UInt8) (before r : RAM) (a : Nat) : Prop :=
  walk r a = ⟨a,True,False,False,True⟩ ∧
  walk r (direct+a) = ⟨a,True,False,False,False⟩ ∧
  BootElf.load f before (walk r a).physical = (Proc.text f).byte a ∧
  BootElf.load f before (walk r (direct+a)).physical = (f[4096+(a-0x100000)]?.getD 0).toNat ∧
  ¬ ((walk r a).executable ∧ ((walk r a).writable ∨ (walk r (direct+a)).writable))

theorem fetchedText (elf : BootElf.accept f = true)
    (h : Tables r (dwords (BootElf.load f before))) {i : Nat} (hi : i < BootElf.textSize f) :
    AtByte f before r (0x100000+i) := by
  have sz := (BootElf.checked elf).2.2.2.1
  obtain ⟨x,y⟩ := walkFrame h (0x100000+i) (by omega)
  obtain ⟨p,q⟩ := BootPages.text (zero elf before) (0x100000+i) (by omega) (by omega)
  unfold AtByte
  rw [x,y,p,q]
  simp [Proc.text, Proc.codeView, hi, BootElf.text elf before hi]

/-- Entry-code acceptance alone allows the segment to end at the jump target. -/
theorem target (elf : BootElf.accept f = true)
    (h : Tables r (dwords (BootElf.load f before))) (size : 0x125 < BootElf.textSize f) :
    AtByte f before r 0x100125 := by
  rw [show 0x100125 = 0x100000 + 0x125 by decide]
  exact fetchedText (i := 0x125) elf h size

theorem linkedByte (elf : BootElf.accept f = true)
    (h : Tables r (dwords (BootElf.load f before))) {ss : List Proc.Site} {s : Proc.Site}
    {base : Nat} (start : 0x100000 ≤ base)
    (ok : Proc.chain (Proc.text f) base ss = true) (mem : s ∈ ss)
    {a : Nat} (lo : s.pc ≤ a) (hi : a < s.fall) : AtByte f before r a := by
  obtain ⟨l,_,u⟩ := Proc.range_of_chain ok mem
  change s.fall ≤ 0x100000 + BootElf.textSize f at u
  have b := fetchedText elf h (i := a-0x100000) (by omega)
  rwa [Nat.add_sub_of_le (by omega : 0x100000 ≤ a)] at b

end FormLang.Machine.LoadedText
