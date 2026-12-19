import FormLang.Machine.BootTables
import FormLang.Machine.BootElf
import FormLang.Machine.Proc

namespace FormLang.Machine.EntryBytes
open BootTables

def initial : Image := #[
  0,0,0,0,0,0,0,0,
  255,255,0,0,0,0x9a,0xaf,0, 255,255,0,0,0,0x92,0xcf,0,
  255,255,0,0,0,0xf2,0xcf,0, 255,255,0,0,0,0xfa,0xaf,0,
  103,0,0,0,0,0x89,0,0, 0,0,0,0,0,0,0,0,
  55,0,0,32,18,0,0,0,0,0, 15,2,112,48,18,0,0,0,0,0,
  128,31,0,0, 0,0,0,0,0,0,0,0]

def payload (f : Image) := f.extract 0x23000 (0x23000+88)

def longNop : Image := #[0x66,0x66,0x2e,15,31,132,0,0,0,0,0]

def padding (err short : Bool) : Image :=
  if short then
    if err then #[0x90] ++ longNop else #[0x66,0x2e,15,31,132,0,0,0,0,0]
  else if err then #[0x66,15,31,132,0,0,0,0,0] else #[15,31,128,0,0,0,0]

def jumpPC (i : Nat) := vector i + (if hasError i then 2 else 4)
def endPC (i : Nat) (short : Bool) := jumpPC i + (if short then 2 else 5)

def slot (f : Image) (i : Nat) :=
  let short := decide (27 ≤ i)
  readLE f (jumpPC i) 1 == some (if short then 0xeb else 0xe9) &&
  matchesAt f (endPC i short) (padding (hasError i) short)

def accept (f : Array UInt8) : Bool :=
  BootElf.accept f && decide (0x430 ≤ BootElf.textSize f ∧ BootElf.dataSize f = 88) &&
  payload f == initial && matchesAt f 0x100215 longNop && (List.range 33).all (slot f)

theorem exactBytes {f : Image} (h : accept f = true) :
    BootElf.layout f ∧ (0x430 ≤ BootElf.textSize f ∧ BootElf.dataSize f = 88) ∧
    payload f = initial ∧ f.extract 0x1215 0x1220 = longNop ∧
    ∀ i, i < 33 → slot f i = true := by
  simp only [accept, BootElf.accept, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    matchesAt, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem gap {f : Image} (h : accept f = true) (i : Nat) (hi : i < 33) :
    let s := decide (27 ≤ i)
    readLE f (jumpPC i) 1 = some (if s then 0xeb else 0xe9) ∧
    matchesAt f (endPC i s) (padding (hasError i) s) = true ∧
    endPC i s + (padding (hasError i) s).size = vector (i+1) := by
  have e := (exactBytes h).2.2.2.2 i hi
  simp only [slot, Bool.and_eq_true, beq_iff_eq] at e
  refine ⟨e.1,e.2,?_⟩
  generalize decide (27 ≤ i) = s
  unfold endPC jumpPC vector
  cases s <;> cases hasError i <;> simp [padding,longNop] <;> omega

theorem multiboot {f : Image} (h : accept f = true) :
    BootElf.word f 4096 = 0x1badb002 ∧ BootElf.word f 4100 = 3 ∧
    (BootElf.word f 4096 + BootElf.word f 4100 + BootElf.word f 4104) % 2^32 = 0 := by
  have e := (exactBytes h).1.1
  simp only [BootElf.header, decide_eq_true_eq] at e
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,b,c⟩ := e
  rw [a,b,c]
  decide

/-- Relative RAM view of the initialized segment, used only within its 88 bytes. -/
def load (d : Image) (off n : Nat) :=
  (Proc.readLE (fun a => d[a.toNat]?.getD 0) off.toUInt64 n).toNat

structure SegmentFields where
  base : Nat
  inclusiveLimit : Nat
  access : Nat
  longMode : Nat
  default32 : Nat
  deriving DecidableEq

def fields (d : Image) (off : Nat) : SegmentFields :=
  let flags := load d (off+6) 1
  let lim := load d off 2 + 65536 * (flags % 16)
  ⟨load d (off+2) 3 + 2^24 * load d (off+7) 1,
   if flags ≥ 128 then lim * 4096 + 4095 else lim,
   load d (off+5) 1, flags / 32 % 2, flags / 64 % 2⟩

/-- Encoded limits, not a claim that long mode enforces segment limits. -/
theorem segments {f : Image} (h : accept f = true) (user code : Bool) :
    let off := if user then (if code then 32 else 24) else (if code then 8 else 16)
    fields (payload f) off = ⟨0,0xffffffff,
      (if code then 0x9a else 0x92) + (if user then 96 else 0),
      code.toNat, (!code).toNat⟩ ∧ off + 7 ≤ load (payload f) 56 2 := by
  rw [(exactBytes h).2.2.1]
  cases user <;> cases code <;> decide

private theorem systemSlot : load initial 0 8 = 0 ∧ fields initial 40 = ⟨0,103,0x89,0,0⟩ ∧
    load initial 48 8 = 0 := by decide

theorem cpuInit {f : Image} (h : accept f = true) :
    let d := payload f
    load d 0 8 = 0 ∧ fields d 40 = ⟨0,103,0x89,0,0⟩ ∧ load d 48 8 = 0 ∧
    load d 56 2 = 55 ∧ load d 58 8 = 0x122000 ∧
    load d 66 2 = 33*16-1 ∧ load d 68 8 = 0x123070 ∧
    load d 76 4 = 0x1f80 ∧ load d 80 8 = 0 := by
  rw [(exactBytes h).2.2.1]
  exact ⟨systemSlot.1, systemSlot.2.1, systemSlot.2.2, by decide⟩

theorem writable {f : Image} (h : accept f = true) (i : Nat) (hi : i < 11) :
    let p := BootElf.ph f 3
    p.flags = 6 ∧ p.base % 4096 = 0 ∧ (p.base + 8*i) % 8 = 0 ∧
    8*i + 8 ≤ p.filesz ∧ p.filesz ≤ p.memsz ∧ p.offset + 8*i + 8 ≤ f.size := by
  have e := exactBytes h
  obtain ⟨_,_,_,_,_,_,bound,_,_,_,seg,_⟩ := e.1
  rw [e.2.1.2] at seg bound
  rw [seg]
  dsimp
  omega

end FormLang.Machine.EntryBytes
