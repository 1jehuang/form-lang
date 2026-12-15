import FormLang.Backend.X64ShippedAccept

/-! Successful-path projection of `_start`, through the immediate far jump.
Intel SDM rev. 093 Vol. 3A (control registers, segmentation, paging and IA-32e
initialization). This is a checked straight-line fragment, not a proof about
hardware, a general decoder, or a timing model. The environment supplies
successful accesses and instruction legality, not register results. -/
namespace FormLang.Architecture.ServiceModeSwitch
open Backend.X64ShippedAccept

/-- File offsets 0x1010 through 0x1048, in i386 instruction order. -/
def literal : List UInt8 :=
  [0xfa, 0xfc, 0x0f, 1, 0x15, 0xa8, 0x10, 0x10, 0,
   0xb8, 0x20, 0, 0, 0, 0x0f, 0x22, 0xe0,
   0xb8, 0, 0x30, 0x10, 0, 0x0f, 0x22, 0xd8,
   0xb9, 0x80, 0, 0, 0xc0, 0x0f, 0x32,
   0x0d, 0, 9, 0, 0, 0x0f, 0x30,
   0x0f, 0x20, 0xc0, 0x0d, 8, 0, 1, 0x80, 0x0f, 0x22, 0xc0,
   0xea, 0x49, 0, 0x10, 0, 8, 0]

theorem staged_bytes : (staged.extract 0x1010 0x1049).data.toList = literal := by
  rw [stagedView.extract]
  decide +kernel

theorem shipped_bytes :
    (Backend.X64ShippedImage.shipped.extract 0x1010 0x1049).data.toList = literal := by
  rw [shippedView.extract]
  decide +kernel

structure Input where
  ip : Nat
  cpl : Nat
  cr0 : Nat
  efer : Nat
  /-- Protected mode, flat 32-bit CS and DS, not VM86. -/
  flatProtected32 : Bool
  pae : Bool
  longMode : Bool
  nx : Bool
  /-- MSRs available, EFER and CR writes legal (including reserved bits). -/
  controlsLegal : Bool
  /-- Stable instruction stream, including identity fetch across PG enable. -/
  fetchOK : Bool
  /-- Six-byte LGDT read, valid present ring-zero L=1 D=0 code descriptor,
  accessible GDT (including any accessed-bit update), legal target. -/
  descriptorsOK : Bool
  /-- No intervening event, fault, monitor interception or external mutation. -/
  uninterrupted : Bool

def admitted (s : Input) : Bool :=
  s.ip == 0x100010 && s.cpl == 0 && s.cr0 < 2^32 && s.efer < 2^64 &&
  s.cr0.testBit 0 && !s.cr0.testBit 31 && !s.efer.testBit 10 &&
  s.flatProtected32 && s.pae && s.longMode && s.nx && s.controlsLegal &&
  s.fetchOK && s.descriptorsOK && s.uninterrupted

def Ready (s : Input) : Prop := admitted s = true

structure Output where
  gdtrSource : Nat
  cr4 : Nat
  cr3 : Nat
  /-- Value written by WRMSR, not a later read of dynamic EFER.LMA. -/
  eferWrite : Nat
  cr0 : Nat
  interrupts : Bool
  direction : Bool
  cs : Nat
  ip : Nat

private def le (xs : List UInt8) (off width : Nat) : Nat :=
  ((xs.drop off).take width).foldr (fun b hi => b.toNat + 256 * hi) 0

private def opcode (xs : List UInt8) (off : Nat) (op : List UInt8) : Bool :=
  (xs.drop off).take op.length == op

/-- Fixed instruction forms. All immediates are read from the stream. ECX
must select IA32_EFER. OR EAX leaves the high half in EDX untouched, so the
combined EDX:EAX update is OR with a zero-extended mask. -/
private def project (xs : List UInt8) (s : Input) : Option Output := do
  guard (xs.length == 57)
  guard (opcode xs 0 [0xfa])
  let interrupts := false
  guard (opcode xs 1 [0xfc])
  let direction := false
  guard (opcode xs 2 [0x0f, 1, 0x15])
  let gdtrSource := le xs 5 4
  guard (opcode xs 9 [0xb8])
  let eax := le xs 10 4
  guard (opcode xs 14 [0x0f, 0x22, 0xe0])
  let cr4 := eax
  guard (opcode xs 17 [0xb8])
  let eax := le xs 18 4
  guard (opcode xs 22 [0x0f, 0x22, 0xd8])
  let cr3 := eax
  guard (opcode xs 25 [0xb9])
  let ecx := le xs 26 4
  guard (opcode xs 30 [0x0f, 0x32] && ecx == 0xc0000080)
  let edxEax := s.efer
  guard (opcode xs 32 [0x0d])
  let edxEax := edxEax ||| le xs 33 4
  guard (opcode xs 37 [0x0f, 0x30])
  let eferWrite := edxEax
  guard (opcode xs 39 [0x0f, 0x20, 0xc0])
  let eax := s.cr0
  guard (opcode xs 42 [0x0d])
  let eax := eax ||| le xs 43 4
  guard (opcode xs 47 [0x0f, 0x22, 0xc0])
  let cr0 := eax
  guard (opcode xs 50 [0xea])
  return ⟨gdtrSource, cr4, cr3, eferWrite, cr0, interrupts, direction, le xs 55 2, le xs 51 4⟩

def run (xs : List UInt8) (s : Input) : Option Output :=
  if admitted s then project xs s else none

structure Effects (t : Output) : Prop where
  gdtrSource : t.gdtrSource = 0x1010a8
  cr4 : t.cr4 = 32
  cr3 : t.cr3 = 0x103000
  lme : t.eferWrite.testBit 8 = true
  nxe : t.eferWrite.testBit 11 = true
  pg : t.cr0.testBit 31 = true
  wp : t.cr0.testBit 16 = true
  ts : t.cr0.testBit 3 = true
  interrupts : t.interrupts = false
  direction : t.direction = false
  cs : t.cs = 8
  ip : t.ip = 0x100049

theorem execute {xs : List UInt8}
    (bytes : xs = (Backend.X64ShippedAccept.staged.extract 0x1010 0x1049).data.toList)
    {s : Input} (h : Ready s) : ∃ t, run xs s = some t ∧ Effects t := by
  unfold Ready at h
  rw [bytes, staged_bytes, run, ite_eq_left h]
  refine ⟨⟨0x1010a8, 32, 0x103000, s.efer ||| 0x900, s.cr0 ||| 0x80010008,
    false, false, 8, 0x100049⟩, rfl, ?_⟩
  constructor <;> first | rfl | (rw [Nat.testBit_or]; exact Bool.or_eq_true_iff.mpr (.inr rfl))

/-- Consistency of the projected premises, not existence of compliant hardware. -/
def exampleInput : Input :=
  ⟨0x100010, 0, 0x11, 0, true, true, true, true, true, true, true, true⟩

theorem witness : Ready exampleInput := by rfl

theorem concrete : ∃ t, run literal exampleInput = some t ∧ Effects t :=
  execute staged_bytes.symm witness

end FormLang.Architecture.ServiceModeSwitch
