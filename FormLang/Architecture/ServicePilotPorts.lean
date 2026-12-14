/-! Port programming between LIDT and the service call in scripts/formboot/boot.S.
Assume successful sequential execution in 64-bit mode of exactly these bytes,
without interference. We project to AL, AH, DX and chronological byte OUTs.
No claim about reaching the slice, device responses, timing or IRQ delivery. -/
namespace FormLang.Architecture.ServicePilotPorts

def bytes : ByteArray := ⟨#[
  0x66,0xba,0xfb,3, 0xb0,0x80, 0xee,
  0x66,0xba,0xf8,3, 0xb0,1, 0xee,
  0x66,0xff,0xc2, 0x31,0xc0, 0xee,
  0x66,0xba,0xfb,3, 0xb0,3, 0xee,
  0xb0,0x34, 0xe6,0x43, 0x66,0xb8,0x0b,0xe9, 0xe6,0x40, 0x88,0xe0, 0xe6,0x40,
  0xb0,0x11, 0xe6,0x20, 0xe6,0xa0,
  0xb0,32, 0xe6,0x21, 0xb0,40, 0xe6,0xa1,
  0xb0,4, 0xe6,0x21, 0xb0,2, 0xe6,0xa1,
  0xb0,1, 0xe6,0x21, 0xe6,0xa1,
  0xb0,0xff, 0xe6,0xa1, 0xb0,0xfe, 0xe6,0x21]⟩

def check (b : ByteArray) : Bool := b.extract 0x10c9 0x1116 == bytes

theorem exact_bytes {b : ByteArray} : check b ↔ b.extract 0x10c9 0x1116 = bytes :=
  beq_iff_eq

abbrev Trace := List (UInt16 × UInt8)

def uart : Trace := [(0x3fb,0x80),(0x3f8,1),(0x3f9,0),(0x3fb,3)]

def pit : Trace := [(0x43,0x34),(0x40,UInt8.ofNat (59659 % 256)),(0x40,UInt8.ofNat (59659 / 256))]

def pic : Trace := [(0x20,0x11),(0xa0,0x11),(0x21,32),(0xa1,40),(0x21,4),(0xa1,2),
  (0x21,1),(0xa1,1),(0xa1,0xff),(0x21,0xfe)]

/-- Decode and execute the fragment, rejecting unknown or truncated instructions.
INC wraps at DX width. XOR EAX,EAX clears both projected accumulator bytes. -/
def run : List UInt8 → UInt8 → UInt8 → UInt16 → Option Trace
  | [], _, _, _ => some []
  | 0x66 :: 0xba :: lo :: hi :: t, al, ah, _ => run t al ah (lo.toUInt16 + 256 * hi.toUInt16)
  | 0x66 :: 0xb8 :: lo :: hi :: t, _, _, dx => run t lo hi dx
  | 0xb0 :: v :: t, _, ah, dx => run t v ah dx
  | 0x88 :: 0xe0 :: t, _, ah, dx => run t ah ah dx
  | 0x66 :: 0xff :: 0xc2 :: t, al, ah, dx => run t al ah (dx + 1)
  | 0x31 :: 0xc0 :: t, _, _, dx => run t 0 0 dx
  | 0xee :: t, al, ah, dx => (run t al ah dx).map ((dx,al) :: ·)
  | 0xe6 :: p :: t, al, ah, dx => (run t al ah dx).map ((p.toUInt16,al) :: ·)
  | _, _, _, _ => none

theorem trace {b : ByteArray} (ok : check b) (al ah : UInt8) (dx : UInt16) :
    run (b.extract 0x10c9 0x1116).data.toList al ah dx = some (uart ++ pit ++ pic) := by
  rw [exact_bytes.mp ok]
  rfl

end FormLang.Architecture.ServicePilotPorts
