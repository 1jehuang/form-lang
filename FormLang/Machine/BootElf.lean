import Std

namespace FormLang.Machine.BootElf

private def half (f : Array UInt8) (p : Nat) :=
  (f[p]?.getD 0).toNat + 256 * (f[p+1]?.getD 0).toNat

def word (f : Array UInt8) (p : Nat) := half f p + 65536 * half f (p+2)

structure Segment where
  kind : Nat
  offset : Nat
  virtualAddr : Nat
  base : Nat
  filesz : Nat
  memsz : Nat
  flags : Nat
  align : Nat
  deriving DecidableEq, Repr

def ph (f : Array UInt8) (n : Nat) : Segment :=
  let p := word f 28 + half f 42 * n
  ⟨word f p, word f (p+4), word f (p+8), word f (p+12), word f (p+16),
    word f (p+20), word f (p+24), word f (p+28)⟩

def entry (f : Array UInt8) := word f 24
def textSize (f : Array UInt8) := (ph f 1).filesz
def dataSize (f : Array UInt8) := (ph f 3).filesz

-- Section metadata is not used by the physical loader.
def header (f : Array UInt8) : Bool := decide (
  word f 0 = 0x464c457f ∧ word f 4 = 0x010101 ∧ word f 8 = 0 ∧ word f 12 = 0 ∧
  word f 16 = 0x30002 ∧ word f 20 = 1 ∧ word f 28 = 52 ∧ word f 36 = 0 ∧
  half f 40 = 52 ∧ half f 42 = 32 ∧ half f 44 = 7 ∧
  word f 4096 = 0x1badb002 ∧ word f 4100 = 3 ∧ word f 4104 = 0xe4524ffb)

-- Four ordered PT_LOADs. Both note descriptors alias the final 40 RO bytes.
def layout (f : Array UInt8) :=
  header f = true ∧ entry f = 0x10000c ∧
  12 < textSize f ∧ textSize f ≤ 0x21000 ∧
  0 < dataSize f ∧ dataSize f ≤ 4096 ∧ 0x23000 + dataSize f ≤ f.size ∧
  ph f 0 = ⟨1,0,0xff000,0xff000,276,276,4,4096⟩ ∧
  ph f 1 = ⟨1,4096,0x100000,0x100000,textSize f,textSize f,5,4096⟩ ∧
  ph f 2 = ⟨1,0x22000,0x121000,0x121000,0x390,0x390,4,4096⟩ ∧
  ph f 3 = ⟨1,0x23000,0x122000,0x122000,dataSize f,0x95008,6,4096⟩ ∧
  ph f 4 = ⟨4,0x22368,0x121368,0x121368,40,40,4,8⟩ ∧
  ph f 5 = ⟨0x6474e553,0x22368,0x121368,0x121368,40,40,4,8⟩ ∧
  ph f 6 = ⟨0x6474e551,0,0,0,0,0,6,4⟩

instance (f : Array UInt8) : Decidable (layout f) := by unfold layout; infer_instance

def accept (f : Array UInt8) : Bool := decide (layout f)

private def put (f : Array UInt8) (s : Segment) (a old : Nat) :=
  if s.kind = 1 ∧ s.base ≤ a ∧ a < s.base + s.memsz then
    if a - s.base < s.filesz then (f[s.offset + (a - s.base)]?.getD 0).toNat else 0
  else old

def load (f : Array UInt8) (before : Nat → Nat) (a : Nat) : Nat :=
  put f (ph f 6) a <| put f (ph f 5) a <| put f (ph f 4) a <|
  put f (ph f 3) a <| put f (ph f 2) a <| put f (ph f 1) a <| put f (ph f 0) a (before a)

variable {f : Array UInt8}

theorem checked (ok : accept f = true) : layout f := of_decide_eq_true ok

theorem entry_eq (ok : accept f = true) : entry f = 0x10000c := (checked ok).2.1

theorem separation (ok : accept f = true) :
    (ph f 0).base + (ph f 0).memsz ≤ (ph f 1).base ∧
    (ph f 1).base + (ph f 1).memsz ≤ (ph f 2).base ∧
    (ph f 2).base + (ph f 2).memsz ≤ (ph f 3).base ∧
    (ph f 3).base + (ph f 3).memsz = 0x1b7008 := by
  obtain ⟨_,_,_,ht,_,_,_,h0,h1,h2,h3,_⟩ := checked ok
  simp only [h0,h1,h2,h3]
  exact ⟨by decide, Nat.add_le_add_left ht _, by decide, by decide⟩

private theorem loaded (ok : accept f = true) (before : Nat → Nat) (a : Nat) :
    load f before a =
      if 0x122000 ≤ a ∧ a < 0x1b7008 then
        if a - 0x122000 < dataSize f then (f[0x23000 + (a - 0x122000)]?.getD 0).toNat else 0
      else if 0x121000 ≤ a ∧ a < 0x121390 then (f[0x22000 + (a - 0x121000)]?.getD 0).toNat
      else if 0x100000 ≤ a ∧ a < 0x100000 + textSize f then (f[4096 + (a - 0x100000)]?.getD 0).toNat
      else if 0xff000 ≤ a ∧ a < 0xff114 then (f[0 + (a - 0xff000)]?.getD 0).toNat
      else before a := by
  obtain ⟨_,_,_,_,_,_,_,h0,h1,h2,h3,h4,h5,h6⟩ := checked ok
  simp [load,h0,h1,h2,h3,h4,h5,h6,put]
  split
  · rfl
  split
  · rw [ite_eq_left (by omega)]
  split
  · rw [ite_eq_left (by omega)]
  split
  · rw [ite_eq_left (by omega)]
  · rfl

theorem text (ok : accept f = true) (before : Nat → Nat) {i : Nat} (hi : i < textSize f) :
    load f before (0x100000 + i) = (f[4096+i]?.getD 0).toNat := by
  have ht := (checked ok).2.2.2.1
  rw [loaded ok, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem ro (ok : accept f = true) (before : Nat → Nat) {i : Nat} (hi : i < 0x390) :
    load f before (0x121000 + i) = (f[0x22000+i]?.getD 0).toNat := by
  rw [loaded ok, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem rwData (ok : accept f = true) (before : Nat → Nat) {i : Nat} (hi : i < dataSize f) :
    load f before (0x122000 + i) = (f[0x23000+i]?.getD 0).toNat := by
  have hd := (checked ok).2.2.2.2.2.1
  rw [loaded ok, ite_eq_left (by omega), Nat.add_sub_cancel_left, ite_eq_left hi]

theorem zeroFill (ok : accept f = true) (before : Nat → Nat) {a : Nat}
    (lo : 0x122000 + dataSize f ≤ a) (hi : a < 0x1b7008) : load f before a = 0 := by
  rw [loaded ok, ite_eq_left (by omega), ite_eq_right (by omega)]

theorem bss (ok : accept f = true) (before : Nat → Nat) {a : Nat}
    (lo : 0x123000 ≤ a) (hi : a < 0x1b7008) : load f before a = 0 := by
  have hd := (checked ok).2.2.2.2.2.1
  exact zeroFill ok before (by omega) hi

end FormLang.Machine.BootElf
