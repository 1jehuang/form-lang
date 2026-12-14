import FormLang.Architecture.ServicePilotAcceptStep
import FormLang.Architecture.ServicePilotCode

/-! # Guest bytes cannot write RFLAGS.IF / IOPL

`ServicePilotAcceptStep.guest_if_stable` is stated over an abstract `Op`
(`sti | cli | popf | other`). This file ties it to the bytes the pilot runs at
CPL 3.

* `bytes`, `check`: the whole user `PT_LOAD` segment of the linked pilot ELF,
  file offset 0x19000..0x191a2 (VA 0x200000..0x2001a2, `R E`, filesz 0x1a2),
  read from `kernel`/`pilot.elf` of `scripts/check-mailbox-boot.sh`. It is the
  fixture `user_entry` 0x200000 (CALL form_invoke; INT 0x81; UD2),
  `fault_probe` 0x200009, `timer_probe` 0x200019, a 7-byte NOPL pad and the
  generated `invoke` procedure 0x200030..0x2001a2 (370 bytes).
* `decodeAt`: a minimal x86-64 decoder (Intel SDM 325462 Vol. 2) that accepts
  only a whitelist of opcodes, with real ModRM/SIB/displacement length
  computation. Anything else, in particular STI `FB`, CLI `FA`, POPF `9D`,
  IRET `CF`, `0F 01` (system group), is rejected (`rejects_if_writers`).
* `listing`: the linear sweep of all 418 bytes decodes into exactly 94
  instructions with no gap and no trailing byte (`sweep_covers`).
* `closed`: every entry the pilot uses (0x200000, 0x200009, 0x200019; cf.
  `ServicePilotEnter.selected`), every fall-through, every JMP/Jcc/CALL target
  and the CALL return address is an instruction start of the sweep, so no
  reachable control transfer lands mid-instruction (RET is the only indirect
  transfer; its target is a premise, the address pushed by the single CALL).
* `opAt`: map from instruction starts to `Op`. Every decoded instruction that
  stays in user mode is `.other` (`opAt_other`); INT 0x81 and UD2 are kernel
  entries (`none`). The SDM semantics of the whitelisted opcodes (PUSH, POP,
  MOV, LEA, TEST, XOR, SUB, CMOVB, Jcc, JMP, CALL, RET, NOP) write at most the
  status flags CF/PF/AF/ZF/SF/OF, never IF or IOPL; this is the reading of
  `Op.other` in `ServicePilotAcceptStep`.
* `guest_bytes_if_stable`, `guest_bytes_then_accept`: any guest run over
  instruction starts of these bytes from user RFLAGS 0x202 keeps IF = 1,
  IOPL = 0, and the next boundary takes the PIC vector.

Gaps: instruction semantics beyond "does not write IF/IOPL" are not modelled;
RET target and post-interrupt resume RIP are premises (they must be
instruction starts); self-modifying code is excluded by the segment being
`R E` (not discharged here, page-table permissions live elsewhere). -/
namespace FormLang.Architecture.ServicePilotGuestIf
open ServicePilotAcceptStep
open Sys.X86Trap (St)

/-- User segment bytes, pilot ELF file offset 0x19000..0x191a2. -/
def bytes : List Nat := [
  0xe8,0x2b,0x00,0x00,0x00, 0xcd,0x81, 0x0f,0x0b,
  0x48,0xc7,0x04,0x25,0x00,0x10,0x20,0x00,0x01,0x00,0x00,0x00, 0x6a,0x01, 0x0f,0x0b,
  0x48,0xc7,0x04,0x25,0x00,0x10,0x20,0x00,0x01,0x00,0x00,0x00, 0x6a,0x01, 0xeb,0xfe,
  0x0f,0x1f,0x80,0x00,0x00,0x00,0x00,
  0x53,0x55,0x41,0x54,0x41,0x55,0x41,0x56,0x41,0x57,0x49,0xbf,0x00,0x00,0x00,0x00,
  0x00,0x00,0x00,0x00,0x48,0xb8,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x49,0xba,
  0xff,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x49,0xb8,0x01,0x00,0x00,0x00,0x00,0x00,
  0x00,0x00,0x49,0xb9,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x4e,0x8d,0x0c,0x0f,
  0x48,0x85,0xd2,0x0f,0x84,0x18,0x01,0x00,0x00,0x48,0x85,0xc9,0x0f,0x84,0xec,0x00,
  0x00,0x00,0x4d,0x8d,0x34,0xf7,0x4d,0x8b,0x1e,0x48,0x8d,0x34,0x06,0x49,0x89,0xd6,
  0x45,0x31,0xed,0x49,0x29,0xc6,0x4d,0x0f,0x42,0xf5,0x4c,0x89,0xf2,0x49,0x89,0xce,
  0x45,0x31,0xed,0x49,0x29,0xc6,0x4d,0x0f,0x42,0xf5,0x4c,0x89,0xf1,0x4d,0x85,0xdb,
  0x0f,0x84,0xb3,0x00,0x00,0x00,0x4d,0x89,0xde,0x45,0x31,0xed,0x49,0x29,0xc6,0x4d,
  0x0f,0x42,0xf5,0x4d,0x89,0xf3,0x4d,0x85,0xdb,0x0f,0x84,0x69,0x00,0x00,0x00,0x4d,
  0x89,0xde,0x45,0x31,0xed,0x49,0x29,0xc6,0x4d,0x0f,0x42,0xf5,0x4d,0x89,0xf3,0x4d,
  0x85,0xdb,0x0f,0x84,0x23,0x00,0x00,0x00,0x48,0xba,0x00,0x00,0x00,0x00,0x00,0x00,
  0x00,0x00,0x49,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x49,0xb9,0x00,0x00,
  0x00,0x00,0x00,0x00,0x00,0x00,0xe9,0x28,0x00,0x00,0x00,0x4d,0x85,0xc9,0x0f,0x84,
  0x15,0x00,0x00,0x00,0x4d,0x89,0xce,0x45,0x31,0xed,0x49,0x29,0xc6,0x4d,0x0f,0x42,
  0xf5,0x4d,0x89,0xf1,0xe9,0x0a,0x00,0x00,0x00,0x49,0xb9,0xff,0x00,0x00,0x00,0x00,
  0x00,0x00,0x00,0xe9,0x2c,0x00,0x00,0x00,0x4d,0x89,0xd6,0x45,0x31,0xed,0x4d,0x29,
  0xce,0x4d,0x0f,0x42,0xf5,0x4c,0x89,0xf3,0x48,0x85,0xdb,0x0f,0x84,0x09,0x00,0x00,
  0x00,0x4d,0x8d,0x0c,0x01,0xe9,0x0a,0x00,0x00,0x00,0x49,0xb9,0x00,0x00,0x00,0x00,
  0x00,0x00,0x00,0x00,0xe9,0x00,0x00,0x00,0x00,0xe9,0x1e,0x00,0x00,0x00,0x48,0xba,
  0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x49,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,
  0x00,0x00,0x49,0xb9,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0xe9,0xdf,0xfe,0xff,
  0xff,0x4c,0x89,0xc0,0x4c,0x89,0xca,0x41,0x5f,0x41,0x5e,0x41,0x5d,0x41,0x5c,0x5d,
  0x5b,0xc3]

def image : ByteArray := ⟨(bytes.map UInt8.ofNat).toArray⟩

def base : Nat := 0x200000

def check (b : ByteArray) := b.extract 0x19000 0x191a2 == image

theorem size : bytes.length = 0x1a2 := by decide +kernel

/-- The first nine bytes are `ServicePilotCode.entry` (CALL; INT 0x81; UD2). -/
theorem entry_agrees : (bytes.take 9).map UInt8.ofNat = ServicePilotCode.entry.data.toList := by
  decide +kernel

/-! ## Minimal decoder -/

inductive Kind where
  /-- Stays in user mode, writes no IF/IOPL; `op` is the opcode (after REX/0F). -/
  | plain (op : Nat)
  | jmp (t : Int)
  | jcc (t : Int)
  | call (t : Int)
  | ret
  | int (n : Nat)
  | ud2
  deriving DecidableEq, Repr

def at_ (c : List Nat) (i : Nat) : Nat := c.getD i 0

def rel32 (c : List Nat) (i : Nat) : Int :=
  let v := at_ c i + 256 * at_ c (i+1) + 65536 * at_ c (i+2) + 16777216 * at_ c (i+3)
  if v < 2^31 then v else (v : Int) - 2^32

def rel8 (c : List Nat) (i : Nat) : Int :=
  let v := at_ c i
  if v < 128 then v else (v : Int) - 256

/-- Bytes taken by ModRM (+SIB, +displacement) starting at `i` (64-bit mode). -/
def modrmLen (c : List Nat) (i : Nat) : Nat :=
  let m := at_ c i
  let md := m / 64
  let rm := m % 8
  if md = 3 then 1 else
  let sib := if rm = 4 then 1 else 0
  let disp :=
    if md = 1 then 1 else if md = 2 then 4
    else if rm = 5 then 4
    else if rm = 4 ∧ at_ c (i+1) % 8 = 5 then 4 else 0
  1 + sib + disp

/-- One-byte opcodes with a ModRM operand: TEST 85, MOV 89/8B, LEA 8D,
XOR 31, SUB 29. -/
def modrmOps : List Nat := [0x85, 0x89, 0x8b, 0x8d, 0x31, 0x29]

/-- Decode at offset `i` relative to VA `base`. Returns kind and length. -/
def decodeAt (c : List Nat) (i : Nat) : Option (Kind × Nat) :=
  let b0 := at_ c i
  let rex := decide (0x40 ≤ b0 ∧ b0 < 0x50)
  let w := rex && decide (b0 / 8 % 2 = 1)
  let p := if rex then 1 else 0
  let o := at_ c (i+p)
  let next (n : Nat) : Int := (base + i + n : Nat)
  if i ≥ c.length then none else
  if 0x50 ≤ o ∧ o < 0x60 then some (.plain o, p+1)                     -- PUSH/POP r64
  else if w ∧ 0xb8 ≤ o ∧ o < 0xc0 then some (.plain o, p+9)            -- MOV r64, imm64
  else if o ∈ modrmOps then some (.plain o, p+1+modrmLen c (i+p+1))
  else if o = 0xc7 ∧ (at_ c (i+p+1) / 8 % 8) = 0 then                  -- MOV r/m64, imm32
    some (.plain o, p+1+modrmLen c (i+p+1)+4)
  else if p = 0 ∧ o = 0x6a then some (.plain o, 2)                     -- PUSH imm8
  else if p = 0 ∧ o = 0xc3 then some (.ret, 1)
  else if p = 0 ∧ o = 0xcd then some (.int (at_ c (i+1)), 2)
  else if p = 0 ∧ o = 0xe8 then some (.call (next 5 + rel32 c (i+1)), 5)
  else if p = 0 ∧ o = 0xe9 then some (.jmp (next 5 + rel32 c (i+1)), 5)
  else if p = 0 ∧ o = 0xeb then some (.jmp (next 2 + rel8 c (i+1)), 2)
  else if o = 0x0f then
    let o2 := at_ c (i+p+1)
    if p = 0 ∧ o2 = 0x0b then some (.ud2, 2)
    else if p = 0 ∧ 0x80 ≤ o2 ∧ o2 < 0x90 then some (.jcc (next 6 + rel32 c (i+2)), 6)
    else if 0x40 ≤ o2 ∧ o2 < 0x50 then some (.plain (0x0f00 + o2), p+2+modrmLen c (i+p+2)) -- CMOVcc
    else if p = 0 ∧ o2 = 0x1f ∧ (at_ c (i+2) / 8 % 8) = 0 then          -- NOP r/m
      some (.plain 0x0f1f, 2+modrmLen c (i+2))
    else none
  else none

/-- Linear sweep from offset `i`: (offset, kind, length) list, `none` on any
undecodable byte or an instruction overrunning the end. -/
def sweep (c : List Nat) : Nat → Nat → Option (List (Nat × Kind × Nat))
  | 0, i => if i = c.length then some [] else none
  | fuel+1, i =>
    if i = c.length then some [] else
    match decodeAt c i with
    | none => none
    | some (k, n) =>
      if n = 0 ∨ i + n > c.length then none
      else (sweep c fuel (i+n)).map ((i, k, n) :: ·)

/-- The decoded user segment: (offset from 0x200000, kind, length). Kinds:
`plain` opcode 0xc7 MOV m64,imm32; 0x6a PUSH imm8; 0xf1f NOPL; 0x50..0x5f
PUSH/POP r64; 0xb8..0xbf MOV r64,imm64; 0x8d LEA; 0x85 TEST; 0x8b/0x89 MOV;
0x31 XOR; 0x29 SUB; 0xf42 CMOVB. Branch targets are absolute VAs. -/
def listing : List (Nat × Kind × Nat) := [
  (0x0, .call 0x200030, 5), (0x5, .int 0x81, 2), (0x7, .ud2, 2), (0x9, .plain 0xc7, 12),
  (0x15, .plain 0x6a, 2), (0x17, .ud2, 2), (0x19, .plain 0xc7, 12), (0x25, .plain 0x6a, 2),
  (0x27, .jmp 0x200027, 2), (0x29, .plain 0xf1f, 7), (0x30, .plain 0x53, 1),
  (0x31, .plain 0x55, 1), (0x32, .plain 0x54, 2), (0x34, .plain 0x55, 2),
  (0x36, .plain 0x56, 2), (0x38, .plain 0x57, 2), (0x3a, .plain 0xbf, 10),
  (0x44, .plain 0xb8, 10), (0x4e, .plain 0xba, 10), (0x58, .plain 0xb8, 10),
  (0x62, .plain 0xb9, 10), (0x6c, .plain 0x8d, 4), (0x70, .plain 0x85, 3),
  (0x73, .jcc 0x200191, 6), (0x79, .plain 0x85, 3), (0x7c, .jcc 0x20016e, 6),
  (0x82, .plain 0x8d, 4), (0x86, .plain 0x8b, 3), (0x89, .plain 0x8d, 4),
  (0x8d, .plain 0x89, 3), (0x90, .plain 0x31, 3), (0x93, .plain 0x29, 3),
  (0x96, .plain 0xf42, 4), (0x9a, .plain 0x89, 3), (0x9d, .plain 0x89, 3),
  (0xa0, .plain 0x31, 3), (0xa3, .plain 0x29, 3), (0xa6, .plain 0xf42, 4),
  (0xaa, .plain 0x89, 3), (0xad, .plain 0x85, 3), (0xb0, .jcc 0x200169, 6),
  (0xb6, .plain 0x89, 3), (0xb9, .plain 0x31, 3), (0xbc, .plain 0x29, 3),
  (0xbf, .plain 0xf42, 4), (0xc3, .plain 0x89, 3), (0xc6, .plain 0x85, 3),
  (0xc9, .jcc 0x200138, 6), (0xcf, .plain 0x89, 3), (0xd2, .plain 0x31, 3),
  (0xd5, .plain 0x29, 3), (0xd8, .plain 0xf42, 4), (0xdc, .plain 0x89, 3),
  (0xdf, .plain 0x85, 3), (0xe2, .jcc 0x20010b, 6), (0xe8, .plain 0xba, 10),
  (0xf2, .plain 0xb8, 10), (0xfc, .plain 0xb9, 10), (0x106, .jmp 0x200133, 5),
  (0x10b, .plain 0x85, 3), (0x10e, .jcc 0x200129, 6), (0x114, .plain 0x89, 3),
  (0x117, .plain 0x31, 3), (0x11a, .plain 0x29, 3), (0x11d, .plain 0xf42, 4),
  (0x121, .plain 0x89, 3), (0x124, .jmp 0x200133, 5), (0x129, .plain 0xb9, 10),
  (0x133, .jmp 0x200164, 5), (0x138, .plain 0x89, 3), (0x13b, .plain 0x31, 3),
  (0x13e, .plain 0x29, 3), (0x141, .plain 0xf42, 4), (0x145, .plain 0x89, 3),
  (0x148, .plain 0x85, 3), (0x14b, .jcc 0x20015a, 6), (0x151, .plain 0x8d, 4),
  (0x155, .jmp 0x200164, 5), (0x15a, .plain 0xb9, 10), (0x164, .jmp 0x200169, 5),
  (0x169, .jmp 0x20018c, 5), (0x16e, .plain 0xba, 10), (0x178, .plain 0xb8, 10),
  (0x182, .plain 0xb9, 10), (0x18c, .jmp 0x200070, 5), (0x191, .plain 0x89, 3),
  (0x194, .plain 0x89, 3), (0x197, .plain 0x5f, 2), (0x199, .plain 0x5e, 2),
  (0x19b, .plain 0x5d, 2), (0x19d, .plain 0x5c, 2), (0x19f, .plain 0x5d, 1),
  (0x1a0, .plain 0x5b, 1), (0x1a1, .ret, 1)]

/-- The linear sweep of the pinned bytes is exactly `listing` (one ~2 s kernel
evaluation of the decoder over all 418 bytes). -/
theorem sweep_eq : sweep bytes 0x1a2 0 = some listing := by decide +kernel

theorem listing_length : listing.length = 94 := by decide

/-- Instruction starts (offsets) and the coverage: lengths tile [0, 0x1a2). -/
def starts : List Nat := listing.map (·.1)

theorem sweep_covers :
    (listing.map (·.2.2)).sum = 0x1a2 ∧ starts.head? = some 0 ∧
    (listing.zip listing.tail).all (fun (a, b) => a.1 + a.2.2 == b.1) = true := by
  decide +kernel

/-- No decoded instruction is STI/CLI/POPF/IRET or any other kind than the whitelist. -/
theorem kinds :
    listing.all (fun e => match e.2.1 with
      | .plain o => o ∈ [0x50,0x53,0x54,0x55,0x56,0x57,0x5b,0x5c,0x5d,0x5e,0x5f,
                         0xb8,0xb9,0xba,0xbf,0x85,0x89,0x8b,0x8d,0x31,0x29,0xc7,0x6a,
                         0x0f42,0x0f1f]
      | .int n => n == 0x81
      | _ => true) = true := by decide +kernel

/-- The decoder rejects the IF/IOPL writers STI/CLI/POPF/IRET at any offset,
with or without a REX prefix. -/
theorem rejects_if_writers (c : List Nat) (i op : Nat) (hi : at_ c i = op)
    (h : op = 0xfa ∨ op = 0xfb ∨ op = 0x9d ∨ op = 0xcf) : decodeAt c i = none := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [decodeAt, hi, modrmOps]

theorem rejects_if_writers_rex (c : List Nat) (i r op : Nat) (hi : at_ c i = r)
    (hr : 0x40 ≤ r ∧ r < 0x50) (h1 : at_ c (i+1) = op)
    (h : op = 0xfa ∨ op = 0xfb ∨ op = 0x9d ∨ op = 0xcf) : decodeAt c i = none := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [decodeAt, hi, h1, hr, modrmOps]

/-! ## Control-flow closure -/

def isStart (i : Nat) : Bool := starts.contains i

def vaStart (t : Int) : Bool := decide (base ≤ t) && isStart (t - base).toNat

/-- Entries used by the pilot, every successor, every direct target and the
CALL return address are instruction starts. -/
theorem closed :
    [0x200000, 0x200009, 0x200019].all (fun a => vaStart a) = true ∧
    listing.all (fun e => match e.2.1 with
      | .plain _ => isStart (e.1 + e.2.2)
      | .jcc t => vaStart t && isStart (e.1 + e.2.2)
      | .jmp t => vaStart t
      | .call t => vaStart t && isStart (e.1 + e.2.2)
      | _ => true) = true := by
  decide +kernel

/-- The CALL is at 0x200000 to 0x200030 (generated `invoke`), returning to 0x200005. -/
theorem call_site : listing.head? = some (0, .call 0x200030, 5) := by decide +kernel

/-! ## Tie to `ServicePilotAcceptStep.Op` -/

def kindOp : Kind → Option Op
  | .int _ | .ud2 => none     -- kernel entry (IDT delivery / #UD)
  | _ => some .other

def kindAt (i : Nat) : Option Kind := (listing.find? (·.1 == i)).map (·.2.1)

/-- The `Op` of the instruction starting at offset `i`, `none` for kernel entries
or non-starts. -/
def opAt (i : Nat) : Option Op := (kindAt i).bind kindOp

theorem opAt_other_all : listing.all (fun e => match opAt e.1 with
    | some .other => true | none => true | _ => false) = true := by decide +kernel

theorem opAt_other (i : Nat) (o : Op) (h : opAt i = some o) : o = .other := by
  unfold opAt at h
  cases hk : kindAt i with
  | none => simp [hk] at h
  | some k => cases k <;> simp_all [kindOp]

theorem execAll_others (os : List Op) (h : ∀ o ∈ os, o = .other) (u : St) :
    execAll os u = some u := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [h o (by simp)]
    simp only [execAll]
    exact ih fun o' m => h o' (List.mem_cons_of_mem _ m)

theorem mapM_other : ∀ (pcs : List Nat) (os : List Op), pcs.mapM opAt = some os →
    ∀ o ∈ os, o = .other
  | [], os, h => by simp at h; subst h; simp
  | p :: ps, os, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hp : opAt p with
    | none => simp [hp] at h
    | some o =>
      cases hr : ps.mapM opAt with
      | none => simp [hp, hr] at h
      | some os' =>
        simp [hp, hr] at h; subst h
        intro o' m
        rcases List.mem_cons.mp m with rfl | m
        · exact opAt_other p o' hp
        · exact mapM_other ps os' hr o' m

/-- Any user-mode run over instruction starts of the pinned bytes is the
identity on the IF/IOPL-relevant state. -/
theorem guest_bytes_identity (pcs : List Nat) (os : List Op) (hos : pcs.mapM opAt = some os)
    (u : St) : execAll os u = some u :=
  execAll_others os (mapM_other pcs os hos) u

/-- Main result: any guest run over instruction starts of the pinned bytes
that stays in user mode (`mapM opAt` succeeds) keeps IF = 1 and IOPL = 0. -/
theorem guest_bytes_if_stable (pcs : List Nat) (os : List Op) (hos : pcs.mapM opAt = some os)
    (u u' : St) (h : Inv u) (e : execAll os u = some u') : Inv u' := by
  rw [guest_bytes_identity pcs os hos u] at e
  cases e; exact h

/-- From the pilot entry state, after any user-mode run of the pinned bytes the
next shadow-free boundary takes the timer vector. -/
theorem guest_bytes_then_accept (pcs : List Nat) (os : List Op) (hos : pcs.mapM opAt = some os)
    (u u' : St) (cs : u.cs = 0x23) (f : u.rflags = 0x202) (e : execAll os u = some u')
    (irr : Nat → Bool) (raised : irr 0 = true) : take (ofPic irr u') = some 32 := by
  rw [guest_bytes_identity pcs os hos u] at e
  cases e
  exact guest_then_accept [] u u cs f rfl irr raised

/-- The pinned check gives the decoded segment. -/
theorem decoded {b : ByteArray} (ok : check b) :
    b.extract 0x19000 0x191a2 = image ∧ sweep bytes 0x1a2 0 = some listing :=
  ⟨beq_iff_eq.mp ok, sweep_eq⟩

#print axioms sweep_eq
#print axioms sweep_covers
#print axioms kinds
#print axioms closed
#print axioms rejects_if_writers
#print axioms rejects_if_writers_rex
#print axioms guest_bytes_if_stable
#print axioms guest_bytes_identity
#print axioms guest_bytes_then_accept

end FormLang.Architecture.ServicePilotGuestIf
