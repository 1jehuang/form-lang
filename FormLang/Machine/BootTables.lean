import Std

namespace FormLang.Machine.BootTables

abbrev Image := Array UInt8

def index (va : Nat) := if va < 0x122000 then 4096 + (va - 0x100000)
  else 0x23000 + (va - 0x122000)

def matchesAt (f : Image) (va : Nat) (bs : Image) : Bool :=
  f.extract (index va) (index va + bs.size) == bs

/-- bootLong through LIDT and the following ECX load, initial GDT through MXCSR,
    and trap saves through PIC EOI. No assertion that privileged operations succeed. -/
def fixed (f : Image) : Bool :=
  matchesAt f 0x100125 #[
    0x89, 0xdb, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x8e, 0xd0, 0x8e, 0xd8, 0x8e,
    0xc0, 0x31, 0xc0, 0x8e, 0xe0, 0x8e, 0xe8, 0xbc, 0x00, 0xd0, 0x16, 0x00,
    0xdb, 0xe3, 0x0f, 0xae, 0x14, 0x25, 0x4c, 0x20, 0x12, 0x00, 0x48, 0x89,
    0x24, 0x25, 0x04, 0x30, 0x12, 0x00, 0x66, 0xc7, 0x04, 0x25, 0x66, 0x30,
    0x12, 0x00, 0x68, 0x00, 0xb8, 0x00, 0x30, 0x12, 0x00, 0x66, 0x89, 0x04,
    0x25, 0x2a, 0x20, 0x12, 0x00, 0xc1, 0xe8, 0x10, 0x88, 0x04, 0x25, 0x2c,
    0x20, 0x12, 0x00, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x0f, 0x00, 0xd8, 0xbf,
    0x70, 0x30, 0x12, 0x00, 0xb8, 0x20, 0x02, 0x10, 0x00, 0xb9, 0x21, 0x00,
    0x00, 0x00, 0x66, 0x89, 0x07, 0xc7, 0x47, 0x02, 0x08, 0x00, 0x00, 0x8e,
    0x89, 0xc2, 0xc1, 0xea, 0x10, 0x66, 0x89, 0x57, 0x06, 0x83, 0xc0, 0x10,
    0x83, 0xc7, 0x10, 0xe2, 0xe5, 0x0f, 0x01, 0x1c, 0x25, 0x42, 0x20, 0x12,
    0x00, 0xb9, 0x81, 0x00, 0x00, 0xc0] &&
  matchesAt f 0x122000 #[
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0x00, 0x00,
    0x00, 0x9a, 0xaf, 0x00, 0xff, 0xff, 0x00, 0x00, 0x00, 0x92, 0xcf, 0x00,
    0xff, 0xff, 0x00, 0x00, 0x00, 0xf2, 0xcf, 0x00, 0xff, 0xff, 0x00, 0x00,
    0x00, 0xfa, 0xaf, 0x00, 0x67, 0x00, 0x00, 0x00, 0x00, 0x89, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x37, 0x00, 0x00, 0x20,
    0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x02, 0x70, 0x30, 0x12, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x80, 0x1f, 0x00, 0x00] &&
  matchesAt f 0x100452 #[
    0xfc, 0x50, 0x53, 0x51, 0x52, 0x56, 0x57, 0x55, 0x41, 0x50, 0x41, 0x51,
    0x41, 0x52, 0x41, 0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57,
    0x48, 0x83, 0x7c, 0x24, 0x78, 0x20, 0x75, 0x1b, 0xb0, 0x20, 0xe6, 0x20]

/-- Field stores at offsets 0,2,6. The final qword at +8 is untouched
    (zero-filled BSS). Model aligned slots by byte address. -/
structure Gate where
  lo : Nat
  control : Nat
  mid : Nat
  upper : Nat

def Gate.target (g : Gate) := g.lo + 65536 * g.mid + 4294967296 * (g.upper % 4294967296)

def gate (eax : Nat) : Gate := ⟨eax % 65536, 0x8e000008, eax / 65536 % 65536, 0⟩

def loopStores : Nat → Nat → Nat → Nat → Option Gate
  | 0, _, _, _ => none
  | n+1, edi, eax, addr =>
    if addr = edi then some (gate eax) else loopStores n (edi+16) (eax+16) addr

theorem loop_exact (n edi eax i : Nat) (hi : i < n) :
    loopStores n edi eax (edi + 16*i) = some (gate (eax + 16*i)) := by
  induction n generalizing edi eax i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [loopStores]
    | succ i =>
      rw [loopStores, ite_eq_right (by omega), show edi + 16*(i+1) = edi+16+16*i by omega,
          ih _ _ i (by omega), show eax + 16*(i+1) = eax+16+16*i by omega]

def vector (i : Nat) := 0x100220 + 16*i

def lookup (i : Nat) := loopStores 33 0x123070 0x100220 (0x123070 + 16*i)

theorem installed (i : Nat) (hi : i < 33) :
    lookup i = some (gate (vector i)) ∧ (gate (vector i)).target = vector i ∧
    16*i + 15 ≤ 0x20f ∧ vector i < 2^32 := by
  refine ⟨loop_exact _ _ _ _ hi, ?_, by omega, ?_⟩
  · simp only [Gate.target, gate, vector]
    omega
  · unfold vector
    omega

/-- Little-endian operand loads fail on truncated images. -/
def readLE (f : Image) (a : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let b ← f[index (a+n)]?
    return (← readLE f a n) + 256^n * b.toNat

def signed (n x : Nat) : Int :=
  if x < 256^n / 2 then x else (x : Int) - 256^n

def jump (f : Image) (pc : Nat) : Option Int := do
  let op ← readLE f pc 1
  guard (op == 0xeb || op == 0xe9)
  let n := if op = 0xeb then 1 else 4
  return (↑(pc+1+n) : Int) + signed n (← readLE f (pc+1) n)

/-- Decode one or two PUSH imm8 instructions followed by JMP. Pushes
    are returned in stack order, with the newest word first. -/
def decode (f : Image) (pc : Nat) : Option (Int × List Int) := do
  guard ((← readLE f pc 1) == 0x6a)
  let a := signed 1 (← readLE f (pc+1) 1)
  if (← readLE f (pc+2) 1) = 0x6a then
    let b := signed 1 (← readLE f (pc+3) 1)
    return (← jump f (pc+4), [b,a])
  else return (← jump f (pc+2), [a])

def hasError (i : Nat) : Bool := [8,10,11,12,13,14,17,21,29,30].contains i

def pushes (i : Nat) : List Int := if hasError i then [↑i] else [↑i,0]

/-- Read the operands of the TSS base patch and the unmodified upper
    fields of the available TSS descriptor, before LTR sets busy. -/
def descriptor (f : Image) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let base ← readLE f 0x10015a 4
  let high ← readLE f 0x12202f 5
  let rsp ← readLE f 0x100139 4
  let iomap ← readLE f 0x100157 2
  let sel ← readLE f 0x100171 4
  let limit ← readLE f 0x122028 2
  return (base % 65536 + 65536 * (base / 65536 % 256) + 2^24 * high,
    rsp, iomap, 0x122000 + (sel / 8)*8, limit)

def tables (f : Image) : Option (Nat × Nat × Nat × Nat × Int) := do
  let edi ← readLE f 0x100179 4
  let eax ← readLE f 0x10017e 4
  let ecx ← readLE f 0x100183 4
  let idtr ← readLE f 0x1001a6 4
  guard ((← readLE f (idtr+2) 8) == edi)
  return (edi, eax, ecx, ← readLE f idtr 2, 0x1001a2 + signed 1 (← readLE f 0x1001a1 1))

def accept (f : Array UInt8) : Bool :=
  fixed f &&
  decide (descriptor f = some (0x123000,0x16d000,104,0x122028,103)) &&
  decide (tables f = some (0x123070,0x100220,33,527,0x100187)) &&
  (List.range 33).all fun i => decide (decode f (vector i) = some (0x100452, pushes i))

theorem layout {f : Image} (h : accept f = true) :
    fixed f = true ∧ descriptor f = some (0x123000,0x16d000,104,0x122028,103) ∧
    tables f = some (0x123070,0x100220,33,527,0x100187) := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

/-- Hardware exception delivery convention, not arbitrary software INT.
    Frame is opaque (normally RIP, CS, flags, RSP, SS). Int denotes a word
    value, with no arithmetic performed on incoming words. -/
def cpu (i : Nat) (error : Int) (frame : List Int) :=
  if hasError i then error :: frame else frame

def dispatch (f : Image) (i : Nat) (stack : List Int) : Option (Int × List Int) := do
  let (edi,eax,ecx,limit,_) ← tables f
  guard (16*i+15 ≤ limit)
  let g ← loopStores ecx edi eax (edi+16*i)
  guard (g.control == 0x8e000008 && g.upper == 0)
  let (pc,ws) ← decode f g.target
  return (pc,ws ++ stack)

theorem toTrap {f : Image} (h : accept f = true) (i : Nat) (hi : i < 33)
    (error : Int) (frame : List Int) :
    dispatch f i (cpu i error frame) =
      some (0x100452, (i : Int) :: (if hasError i then error else 0) :: frame) := by
  have ht := (layout h).2.2
  have ⟨hg,ha,hl,_⟩ := installed i hi
  unfold lookup at hg
  simp only [accept, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hd := h.2 i hi
  simp only [dispatch, ht, hl, guard, pure, bind, Option.bind, ite_true, hg, ha, hd]
  cases he : hasError i <;> simp [pushes, cpu, he, gate]

end FormLang.Machine.BootTables
