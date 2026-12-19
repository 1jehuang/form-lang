import FormLang.Machine.KernelLink
import FormLang.Machine.TableBytes
import FormLang.Machine.InstalledGates

namespace FormLang.Machine.BootRAM
open Proc Observable BootTables BootEntryCode
open InstalledGates (slot get)

def setup (f : Proc.File) (before : BootPages.RAM) := InstalledGates.setup (TableBytes.setup f before)
def pushed (f : Proc.File) (before : BootPages.RAM) := Proc.writeLE (setup f before) 0x16cff8 0x10020b 8

variable {i : Inputs} {f : File} {k : Kernel.Image}

private theorem keep (f : File) (before : BootPages.RAM) :
    InstalledGates.preservesUpper (TableBytes.setup f before) f before := by
  intro j hj p l u
  unfold slot at u
  simp only [TableBytes.setup, ite_eq_right (by omega : ¬ (0x124000 ≤ p.toNat ∧ p.toNat < 0x12d000))]

theorem fields (f : File) (before : BootPages.RAM) :
    get (setup f before) 0x123004 8 = 0x16d000 ∧ get (setup f before) 0x123066 2 = 104 ∧
    get (setup f before) 0x12202a 2 = 0x3000 ∧ get (setup f before) 0x12202c 1 = 0x12 :=
  InstalledGates.fields _

theorem bridge (h : Kernel.Certified i f k) (before : BootPages.RAM)
    (j : Nat) (hj : j < 33) (stack : List Int) :
    (InstalledGates.fetch (setup f before) j).target = vector j ∧
    decode f (InstalledGates.fetch (setup f before) j).target = some (0x100452, pushes j) ∧
    InstalledGates.deliver (setup f before) f j stack = dispatch f j stack :=
  InstalledGates.bridge h.elf (keep f before) h.tables j hj stack

theorem frame (f : File) (before : BootPages.RAM) (p : UInt64) (l : p.toNat < 0x16cff8) :
    pushed f before p = setup f before p := by
  apply write_away
  intro j hj eq
  rw [← eq, UInt64.toNat_add, UInt64.toNat_ofNat'] at l
  change (0x16cff8 + j % 2^64) % 2^64 < 0x16cff8 at l
  omega

theorem returnPC (f : File) (before : BootPages.RAM) :
    Proc.readLE (pushed f before) 0x16cff8 8 = 0x10020b := read_write_q _ _ _

theorem deliver (h : Kernel.Certified i f k) (before : BootPages.RAM)
    (j : Nat) (hj : j < 33) (error : Int) (stack : List Int) :
    InstalledGates.deliver (pushed f before) f j (cpu j error stack) =
      some (0x100452, (j : Int) :: (if hasError j then error else 0) :: stack) := by
  have e (a n : Nat) (u : a+n ≤ 0x16cff8) : get (pushed f before) a n = get (setup f before) a n :=
    InstalledGates.congrGet (by omega) fun p _ hi => frame f before p (by omega)
  have g : InstalledGates.fetch (pushed f before) j = InstalledGates.fetch (setup f before) j := by
    unfold InstalledGates.fetch
    rw [e _ 2 (by unfold slot; omega), e _ 4 (by unfold slot; omega),
      e (slot j+6) 2 (by unfold slot; omega), e _ 8 (by unfold slot; omega)]
  rw [InstalledGates.deliver, g]
  exact InstalledGates.trap h.elf (keep f before) h.tables j hj error stack

private theorem unchanged (f : File) (before : BootPages.RAM) (a : Nat)
    (ha : a < 0x122000 ∨ 0x124000 ≤ a ∧ a < 0x12d000) :
    TableBytes.bytes (pushed f before) a = TableBytes.bytes (TableBytes.setup f before) a := by
  have eq : (UInt64.ofNat a).toNat = a := by simp; omega
  unfold TableBytes.bytes
  rw [frame _ _ _ (by omega), setup]
  apply congrArg UInt8.toNat
  apply InstalledGates.frame <;> try omega
  intro j hj
  unfold slot
  omega

theorem fetch (h : Kernel.Certified i f k) (before : BootPages.RAM) :
    codeView f (TableBytes.bytes (pushed f before)) = text f := by
  have sz := (BootElf.checked h.elf).2.2.2.1
  simp only [text, codeView, Code.mk.injEq, true_and]
  funext p
  split
  · rename_i hp
    rw [unchanged _ _ _ (by omega)]
    have e := TableBytes.fetched h.elf before (i := p-0x100000) (by omega)
    rw [Nat.add_sub_of_le hp.1] at e
    simpa only [text, codeView, ite_eq_left hp] using e
  · rfl

theorem fetchSetup (h : Kernel.Certified i f k) (before : BootPages.RAM) :
    codeView f (TableBytes.bytes (setup f before)) = text f := by
  have sz := (BootElf.checked h.elf).2.2.2.1
  rw [← fetch h before]
  simp only [codeView, Code.mk.injEq, true_and]
  funext p
  split
  · have eq : (UInt64.ofNat p).toNat = p := by simp; omega
    unfold TableBytes.bytes
    rw [frame _ _ _ (by omega)]
  · rfl

theorem tables (h : Kernel.Certified i f k) (before : BootPages.RAM) :
    LoadedText.Tables (dwords (TableBytes.bytes (pushed f before))) (dwords (BootElf.load f before)) := by
  intro a l u e
  rw [← TableBytes.tables h.elf before a l u e]
  unfold dwords
  repeat rw [unchanged _ _ _ (by omega)]

theorem wx (h : Kernel.Certified i f k) (before : BootPages.RAM) {j : Nat}
    (hj : j < BootElf.textSize f) :
    LoadedText.AtByte f before (dwords (TableBytes.bytes (pushed f before))) (0x100000+j) :=
  LoadedText.fetchedText h.elf (tables h before) hj

end FormLang.Machine.BootRAM
