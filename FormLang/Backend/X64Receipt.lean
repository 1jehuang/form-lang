import Std

/-!
Paired SERVICE reporting only. File offsets below are for the linked ELF32
container, instructions are long mode. We model the reporting slice, not
instruction fetch, the scheduler, the ELF loader or a physical UART.
-/
namespace FormLang.Backend.X64.Receipt

abbrev Bytes := List UInt8
abbrev Word := BitVec 64

def ascii (d : Nat) := UInt8.ofNat (if d < 10 then 48 + d else 87 + d)

/-- Independent big-endian radix specification. -/
def digits : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, x => ascii (x / 16^n) :: digits n (x % 16^n)

def field (x : Nat) := digits 16 x ++ [32]
def line (slot ok value : Nat) := field slot ++ field ok ++ field value ++ [10]

theorem width (slot ok value : Nat) : (line slot ok value).length = 52 := by
  have len (n x : Nat) : (digits n x).length = n := by
    induction n generalizing x <;> simp_all [digits]
  simp [line, field, len]

-- AND AL,15 / CMP AL,10 / JB / ADD AL,39 / ADD AL,48.
private def alDigit (x : Word) : UInt8 :=
  let al := x.toNat % 16
  UInt8.ofNat ((if al < 10 then al else al + 39) + 48)

private theorem digit_eq (x : Word) : alDigit x = ascii (x.toNat % 16) := by
  unfold alDigit ascii
  dsimp
  split <;> congr 1 <;> omega

/-- RCX iterations, then MOV AL,32 and fall through to putc. Each completed
putc contributes its saved AH once, irrespective of the number of polls. -/
def hexLoop : Nat → Word → Bytes
  | 0, _ => [32]
  | n+1, r =>
    let next := r.rotateLeft 4
    alDigit next :: hexLoop n next

private theorem rol (r : Word) :
    (r.rotateLeft 4).toNat % 16 = r.toNat / 2^60 ∧
    (r.rotateLeft 4).toNat / 16 = r.toNat % 2^60 := by
  rw [BitVec.toNat_rotateLeft_eq_add]
  have := r.isLt
  change (r.toNat * 16 + r.toNat / 2^60) % 2^64 % 16 = _ ∧
    (r.toNat * 16 + r.toNat / 2^60) % 2^64 / 16 = _
  constructor
  · omega
  · rw [show 2^64 = 16 * 2^60 by decide, Nat.mod_mul_right_div_self]
    congr 1
    omega

-- The low part below `scale` contains already printed digits.
private theorem loop_eq (n scale : Nat) (r : Word) (h : scale * 16^n = 2^64) :
    hexLoop n r = digits n (r.toNat / scale) ++ [32] := by
  induction n generalizing scale r with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    have hs : scale * 16^n = 2^60 := by omega
    have hn : 16 * scale * 16^n = 2^64 := by rw [Nat.mul_assoc, hs]
    simp only [hexLoop, digit_eq, (rol r).1, ih _ _ hn, digits, List.cons_append]
    rw [Nat.div_div_eq_div_mul r.toNat scale, hs, ← Nat.div_div_eq_div_mul,
      (rol r).2, ← hs, Nat.mod_mul_right_div_self]

theorem hex_eq (r : Word) : hexLoop 16 r = field r.toNat := by
  simpa [field] using loop_eq 16 1 r (by decide)

/-- Read exactly n lower-case digits, preserving the remaining stream. -/
def readDigits : Nat → Bytes → Option (Nat × Bytes)
  | 0, bs => some (0, bs)
  | _+1, [] => none
  | n+1, b::bs => do
    let d := if b < 58 then b.toNat - 48 else b.toNat - 87
    guard (d < 16 && ascii d == b)
    let (v, tail) ← readDigits n bs
    return (d * 16^n + v, tail)

theorem roundtrip (n x : Nat) (tail : Bytes) (h : x < 16^n) :
    readDigits n (digits n x ++ tail) = some (x, tail) := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by omega
    subst x; rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm] at h
    have pos : 0 < 16^n := Nat.pow_pos (by decide)
    have lt := (Nat.div_lt_iff_lt_mul pos).mpr h
    have inv : ∀ d : Fin 16, (if ascii d.val < 58 then (ascii d.val).toNat - 48
      else (ascii d.val).toNat - 87) = d.val := by decide
    have eq := inv ⟨_,lt⟩
    dsimp only at eq
    simp [digits, readDigits, eq, lt, ih _ (Nat.mod_lt _ pos), guard,
      Nat.mul_comm (x / 16^n), Nat.div_add_mod]

/-- Finite LSR samples for one putc. On exhaustion no OUT has occurred. -/
def poll (ah : UInt8) : Bytes → Option (Nat × UInt8)
  | [] => none
  | al::rest => if al &&& 0x20 == 0 then poll ah rest else some (0x3f8, ah)

theorem putc (ah : UInt8) (samples : Bytes) :
    poll ah samples = if samples.any (fun b => b &&& 0x20 != 0) then some (0x3f8, ah) else none := by
  induction samples with
  | nil => rfl
  | cons b bs ih => by_cases h : b &&& 0x20 = 0 <;> simp [poll, h, ih]

inductive Stop where
  | ret | halt (debugExit : Nat)
  deriving DecidableEq, Repr
abbrev Output := Bytes × Stop

def banner (success : Bool) : Bytes :=
  (if success then "FORM BOOT DONE\n" else "FORM BOOT FAIL\n").toUTF8.data.toList

-- LODSB with DF clear, TEST/JZ, CALL putc. No implicit newline.
def puts : Bytes → Bytes
  | [] => []
  | b::bs => if b = 0 then [] else b :: puts bs

def finish (success : Bool) : Output :=
  (puts (banner success ++ [0]), .halt (if success then 0x10 else 0x11))

theorem terminal (s : Bool) :
    finish s = (banner s, .halt (if s then 16 else 17)) := by cases s <;> decide

structure Frame where
  vector : Word -- [rsp+128] after CALL
  slot : Word   -- [rbx+32]
  ok : Word     -- [[rbx+24]]
  value : Word  -- [[rbx+24]+8]

-- Restricted branch and operand language shared by execution and encoding.
inductive Dest where | yielded | aborted | valid | failed
inductive Test where
  | yieldEq | exitNe | okAbove | valueAbove | okNe | valueNe
inductive Src where | slot | ok | value | zero

def Test.taken (f : Frame) : Test → Bool
  | .yieldEq => f.vector == 128
  | .exitNe => f.vector != 129
  | .okAbove => decide (f.ok > 1)
  | .valueAbove => decide (f.value > 255)
  | .okNe => f.ok != 0
  | .valueNe => f.value != 0

def Src.load (f : Frame) : Src → Word
  | .slot => f.slot
  | .ok => f.ok
  | .value => f.value
  | .zero => 0

def branches : List (Test × Dest) := [(.yieldEq,.yielded), (.exitNe,.aborted),
  (.okAbove,.failed), (.valueAbove,.failed), (.okNe,.valid), (.valueNe,.failed)]

def fields (abort : Bool) : List Src :=
  if abort then [.slot,.zero,.zero] else [.slot,.ok,.value]

def route (f : Frame) : List (Test × Dest) → Dest
  | [] => .valid
  | (t,d)::ts => if t.taken f then d else route f ts

def emit (f : Frame) (abort : Bool) : Output :=
  ((fields abort).flatMap (fun s => hexLoop 16 (s.load f)) ++ [10], .ret)

def trace (f : Frame) : Output :=
  match route f branches with
  | .yielded => ([],.ret)
  | .failed => finish false
  | .valid => emit f false
  | .aborted => emit f true

/-- Timer IRQs are acknowledged outside trace, without serial output. -/
def interrupt (f : Frame) : Output := if f.vector = 32 then ([],.ret) else trace f

def canonical (ok value : Nat) := (ok = 0 ∧ value = 0) ∨ (ok = 1 ∧ value < 256)
instance (a b : Nat) : Decidable (canonical a b) := by unfold canonical; infer_instance

def spec (f : Frame) : Output :=
  if f.vector = 32 ∨ f.vector = 128 then ([],.ret)
  else if f.vector ≠ 129 then (line f.slot.toNat 0 0,.ret)
  else if canonical f.ok.toNat f.value.toNat then
    (line f.slot.toNat f.ok.toNat f.value.toNat,.ret)
  else (banner false,.halt 17)

private theorem emit_eq (f : Frame) (b : Bool) : emit f b =
    (line f.slot.toNat (if b then 0 else f.ok.toNat) (if b then 0 else f.value.toNat),.ret) := by
  cases b <;> simp [emit, fields, Src.load, hex_eq, line, List.append_assoc]

theorem interrupt_eq (f : Frame) : interrupt f = spec f := by
  by_cases timer : f.vector = 32
  · simp [interrupt, timer, spec]
  by_cases y : f.vector = 128
  · simp [interrupt, trace, route, branches, Test.taken, y, spec]
  by_cases e : f.vector = 129
  · simp only [interrupt, ↓reduceIte, trace, branches, route, Test.taken, e,
      spec, emit_eq, terminal]
    simp [canonical, BitVec.lt_def, ← BitVec.toNat_inj]
    by_cases a : 1 < f.ok.toNat <;> by_cases b : 255 < f.value.toNat <;>
      by_cases c : f.ok.toNat = 0 <;> by_cases d : f.value.toNat = 0 <;>
      simp [a,b,c,d] <;> omega
  · simp at timer y e
    simp [interrupt, timer, trace, branches, route, Test.taken, e, y, spec, emit_eq]

/-! Encoder for the fixed linked profile. PC here is a **file offset**:
both supervisor LOADs have VA = file offset + 0xff000. Thus relative
branches work unchanged, but the banner pointers require relocation. -/
private def le : Nat → Nat → Bytes
  | 0,_ => []
  | n+1,x => UInt8.ofNat x :: le n (x / 256)

private def rel (op : Bytes) (size pc target : Nat) : Bytes :=
  op ++ le size (256^size + target - (pc + op.length + size))

private def call := rel [0xe8] 4
private def Dest.pc : Dest → Nat
  | .yielded => 0x140c
  | .valid => 0x13cc
  | .aborted => 0x13ee
  | .failed => 0x2050

-- CMP operands, Jcc opcode and displacement width. The first status
-- compare includes MOV RSI,[RBX+24] after the exit-vector guard.
private def Test.encoding : Test → Bytes × Bytes × Nat
  | .yieldEq => ([0x48,0x81,0xbc,0x24] ++ le 4 128 ++ le 4 128,[0x74],1)
  | .exitNe => ([0x48,0x81,0xbc,0x24] ++ le 4 128 ++ le 4 129,[0x75],1)
  | .okAbove => ([0x48,0x8b,0x73,24, 0x48,0x83,0x3e,1],[0x0f,0x87],4)
  | .valueAbove => ([0x48,0x81,0x7e,8] ++ le 4 255,[0x0f,0x87],4)
  | .okNe => ([0x48,0x83,0x3e,0],[0x75],1)
  | .valueNe => ([0x48,0x83,0x7e,8,0],[0x0f,0x85],4)

private def encodeGuards : Nat → List (Test × Dest) → Bytes
  | _, [] => []
  | pc, (t,d)::ts =>
    let (cmp,j,w) := t.encoding
    let head := cmp ++ rel j w (pc + cmp.length) d.pc
    head ++ encodeGuards (pc + head.length) ts

private def Src.mov : Src → Bytes
  | .slot => [0x48,0x8b,0x43,32]
  | .ok => [0x48,0x8b,6]
  | .value => [0x48,0x8b,0x46,8]
  | .zero => [0x31,0xc0]

private def encodeFields : Nat → List Src → Bytes
  | pc, [] => [0xb0,10] ++ call (pc+2) 0x2031
  | pc, s::ss =>
    let next := pc + s.mov.length
    s.mov ++ call next 0x2010 ++ encodeFields (next+5) ss

def traceBytes := encodeGuards 0x1383 branches ++
  encodeFields Dest.valid.pc (fields false) ++ [0xc3] ++
  encodeFields Dest.aborted.pc (fields true) ++ [0xc3]

def hexBytes : Bytes :=
  [0x48,0x89,0xc7, 0xb9] ++ le 4 16 ++
  [0x48,0xc1,0xc7,4, 0x89,0xf8, 0x24,15, 0x3c,10] ++
  rel [0x72] 1 0x2022 0x2026 ++ [4,39, 4,48] ++ call 0x2028 0x2031 ++
  rel [0xe2] 1 0x202d 0x2018 ++ [0xb0,32]

def putcBytes : Bytes := [0x88,0xc4, 0x66,0xba] ++ le 2 0x3fd ++ [0xec, 0xa8,0x20] ++
  rel [0x74] 1 0x203a 0x2037 ++ [0x88,0xe0, 0x66,0xba] ++ le 2 0x3f8 ++ [0xee,0xc3]

def finishBytes : Bytes :=
  [0xbe] ++ le 4 (0xff000+0x1d94) ++ [0xbb] ++ le 4 16 ++ rel [0xeb] 1 0x204e 0x205a ++
  [0xbe] ++ le 4 (0xff000+0x1da4) ++ [0xbb] ++ le 4 17 ++
  [0xac, 0x84,0xc0] ++ rel [0x74] 1 0x205d 0x2066 ++ call 0x205f 0x2031 ++
  rel [0xeb] 1 0x2064 0x205a ++ [0x89,0xd8, 0xe7,0xf4, 0xf4]

private def loadHeader (off va len flags : Nat) : Bytes :=
  [1,off,va,va,len,len,flags,4096].flatMap (le 4)

-- Lock ELF identity, e_phoff, e_phentsize, e_phnum and program headers.
-- No dependence on section names, symbol table contents or objdump.
def spans : List (Nat × Bytes) := [
  (0, [127,69,76,70,1,1,1] ++ List.replicate 9 0 ++ [2,0,3,0] ++
    le 4 1 ++ le 4 0x100010 ++ le 4 52),
  (40, [52,0,32,0,5,0]),
  (52, loadHeader 0x1000 0x100000 0xdb4 5 ++ loadHeader 0x2000 0x101000 0x16000 6 ++
    loadHeader 0x18000 0x117000 0xc39 5 ++ loadHeader 0x19000 0x200000 0x1c2 5 ++
    [0x6474e551,0,0,0,0,0,6,4].flatMap (le 4)),
  (0x1282, [0x48,0x83,0x7c,0x24,120,32] ++ rel [0x75] 1 0x1288 0x1290 ++
    [0xb0,32,0xe6,32] ++ rel [0xeb] 1 0x128e 0x1295 ++ call 0x1290 0x1383),
  (0x132e, [0x48,0x85,0xc0] ++ rel [0x0f,0x84] 4 0x1331 0x2044),
  (0x1383, traceBytes),
  (0x1d94, banner true ++ [0] ++ banner false ++ [0]),
  (0x2010, hexBytes), (0x2031, putcBytes), (0x2044, finishBytes),
  (0xa018, le 8 0x107000 ++ le 8 0x201000),
  (0x14018, le 8 0x111000 ++ le 8 0x202000)]

set_option maxRecDepth 4096 in
theorem boundaries :
    0x1383 + (encodeGuards 0x1383 branches).length = Dest.valid.pc ∧
    Dest.valid.pc + (encodeFields Dest.valid.pc (fields false)).length + 1 = Dest.aborted.pc ∧
    Dest.aborted.pc + (encodeFields Dest.aborted.pc (fields true)).length = Dest.yielded.pc ∧
    0x1383 + traceBytes.length = 0x140d ∧ 0x2010 + hexBytes.length = 0x2031 ∧
    0x2031 + putcBytes.length = 0x2044 ∧ 0x2044 + finishBytes.length = 0x206b := by decide

def accept (b : ByteArray) : Bool := b.size >= 0x191c2 && spans.all fun (off,bs) =>
  b.extract off (off + bs.length) == ByteArray.mk bs.toArray

theorem linked {b : ByteArray} (h : accept b) {off bs} (inside : (off,bs) ∈ spans) :
    b.extract off (off + bs.length) = ByteArray.mk bs.toArray := by
  simp only [accept, Bool.and_eq_true, List.all_eq_true] at h
  have e := h.2 (off,bs) inside
  change (b.extract off (off + bs.length) == ByteArray.mk bs.toArray) = true at e
  exact eq_of_beq e

/-- Strict wire reader, intentionally narrower than Python's split/int.
In particular the third trailing space and LF are mandatory. -/
def readField (bs : Bytes) : Option (Nat × Bytes) := do
  let (x, 32::rest) ← readDigits 16 bs | none
  return (x,rest)

def readLine (slot : Nat) (bs : Bytes) : Option (Option UInt8 × Bytes) := do
  let (s,bs) ← readField bs
  guard (s = slot)
  let (ok,bs) ← readField bs
  let (value,10::rest) ← readField bs | none
  guard (canonical ok value)
  return (if ok = 1 then some (UInt8.ofNat value) else none,rest)

def readPair (bs : Bytes) : Option (Option UInt8 × Option UInt8) := do
  let (a,bs) ← readLine 0x201000 bs
  let (b,last) ← readLine 0x202000 bs
  guard (last = banner true)
  return (a,b)

private theorem read_field (n : Nat) (tail : Bytes) (h : n < 2^64) :
    readField (field n ++ tail) = some (n,tail) := by
  unfold field readField
  rw [List.append_assoc, roundtrip _ _ _ h]
  rfl

private theorem read_line (s a v : Nat) (tail : Bytes) (hs : s < 2^64) (h : canonical a v) :
    readLine s (line s a v ++ tail) =
      some ((if a = 1 then some (UInt8.ofNat v) else none),tail) := by
  unfold canonical at h
  have ha : a < 2^64 := by omega
  have hv : v < 2^64 := by omega
  simp [readLine, line, List.append_assoc, read_field _ _ hs, read_field _ _ ha,
    read_field _ _ hv, guard, show canonical a v from h]

/-- The ordered success case is conditional on two completed exits and entry
into done. Fault lines cannot be distinguished from invalid exits on wire. -/
def exitFrame (s : Word) : Option UInt8 → Frame
  | none => ⟨129,s,0,0⟩
  | some v => ⟨129,s,1,BitVec.ofNat 64 v.toNat⟩

private theorem exit_line (s : Word) (x : Option UInt8) (tail : Bytes) :
    readLine s.toNat ((interrupt (exitFrame s x)).1 ++ tail) = some (x,tail) := by
  have aux (a v : Word) (h : canonical a.toNat v.toNat) :
      readLine s.toNat ((interrupt ⟨129,s,a,v⟩).1 ++ tail) =
        some ((if a.toNat = 1 then some (UInt8.ofNat v.toNat) else none),tail) := by
    rw [interrupt_eq]
    simpa [spec,h] using read_line _ _ _ tail s.isLt h
  cases x with
  | none => exact aux 0 0 (by decide)
  | some v =>
    have lt : v.toNat < 2^64 := Nat.lt_trans v.toNat_lt (by decide)
    have ev : (BitVec.ofNat 64 v.toNat).toNat = v.toNat := Nat.mod_eq_of_lt lt
    have h : canonical (1 : Word).toNat (BitVec.ofNat 64 v.toNat).toNat :=
      Or.inr ⟨rfl, ev.symm ▸ v.toNat_lt⟩
    simpa [exitFrame, ev, Nat.mod_eq_of_lt lt] using aux 1 _ h

def transcript (a b : Option UInt8) : Bytes :=
  (interrupt (exitFrame 0x201000 a)).1 ++
    ((interrupt (exitFrame 0x202000 b)).1 ++ (finish true).1)

theorem paired (a b : Option UInt8) : readPair (transcript a b) = some (a,b) := by
  have first := exit_line 0x201000 a
  have second := exit_line 0x202000 b
  change ∀ tail, readLine 0x201000 _ = some (a,tail) at first
  change ∀ tail, readLine 0x202000 _ = some (b,tail) at second
  simp at first second
  simp [transcript, readPair, first, second, terminal, guard]

/-! Restricted decoding on checked images. Branches in trace are all
forward. Read the displacements from the image, not the symbol table.
The exact span check separately covers calls, returns and helper bodies. -/
private def natLE : Bytes → Nat
  | [] => 0
  | b::bs => b.toNat + 256 * natLE bs

private def destAt : Nat → Option Dest
  | 0x140c => some .yielded
  | 0x13cc => some .valid
  | 0x13ee => some .aborted
  | 0x2050 => some .failed
  | _ => none

private def decodeBranches : Nat → Nat → Bytes → Option (List (Test × Dest))
  | 0,pc,_ => if pc = 0x13cc then some [] else none
  | n+1,pc,bs => do
    let tests : List Test := [.yieldEq,.exitNe,.okAbove,.valueAbove,.okNe,.valueNe]
    let t ← tests.find? fun t =>
      let (cmp,j,_) := t.encoding
      bs.take (cmp.length+j.length) == cmp ++ j
    let (cmp,j,w) := t.encoding
    let pre := cmp.length + j.length
    let next := pc + pre + w
    let d ← destAt (next + natLE ((bs.drop pre).take w))
    return (t,d) :: (← decodeBranches n next (bs.drop (pre+w)))

private def decodeFields : Nat → Bytes → Option (List Src)
  | 0, 0xb0::10::0xe8::_ => some []
  | n+1, 0x48::0x8b::0x43::32::0xe8::bs => (decodeFields n (bs.drop 4)).map (.slot :: ·)
  | n+1, 0x48::0x8b::6::0xe8::bs => (decodeFields n (bs.drop 4)).map (.ok :: ·)
  | n+1, 0x48::0x8b::0x46::8::0xe8::bs => (decodeFields n (bs.drop 4)).map (.value :: ·)
  | n+1, 0x31::0xc0::0xe8::bs => (decodeFields n (bs.drop 4)).map (.zero :: ·)
  | _,_ => none

private def slice (b : ByteArray) (off len : Nat) := (b.extract off (off+len)).data.toList

private theorem slice_eq {b : ByteArray} (h : accept b) {off bs} (m : (off,bs) ∈ spans) :
    slice b off bs.length = bs := by
  unfold slice
  rw [linked h m]

structure Program where
  guards : List (Test × Dest)
  valid : List Src
  aborted : List Src
  count : Nat
  fail : Bytes
  done : Bytes

def decode (code hex messages : Bytes) : Option Program := do
  let guards ← decodeBranches 6 0x1383 code
  let valid ← decodeFields 3 (code.drop (0x13cc-0x1383))
  let aborted ← decodeFields 3 (code.drop (0x13ee-0x1383))
  return ⟨guards,valid,aborted,natLE ((hex.drop 4).take 4),messages.drop 16,messages.take 16⟩

def program (b : ByteArray) := decode (slice b 0x1383 138) (slice b 0x2010 33) (slice b 0x1d94 32)

def expected : Program := ⟨branches,fields false,fields true,16,banner false ++ [0],banner true ++ [0]⟩

set_option maxRecDepth 4096 in
private theorem fixed_decode : decode traceBytes hexBytes (banner true ++ [0] ++ banner false ++ [0]) =
    some expected := by rfl

set_option maxRecDepth 4096 in
theorem decoded {b} (h : accept b) : program b = some expected := by
  have t := slice_eq h (off := 0x1383) (bs := traceBytes) (by
    unfold spans; iterate 5 apply List.Mem.tail
    exact .head _)
  have x := slice_eq h (off := 0x2010) (bs := hexBytes) (by
    unfold spans; iterate 7 apply List.Mem.tail
    exact .head _)
  have m := slice_eq h (off := 0x1d94) (bs := banner true ++ [0] ++ banner false ++ [0]) (by
    unfold spans; iterate 6 apply List.Mem.tail
    exact .head _)
  rw [show traceBytes.length = 138 by decide] at t
  rw [show hexBytes.length = 33 by decide] at x
  rw [show (banner true ++ [0] ++ banner false ++ [0] : Bytes).length = 32 by decide] at m
  rw [program,t,x,m,fixed_decode]

def Program.run (p : Program) (f : Frame) : Output :=
  let row := fun (ss : List Src) => (ss.flatMap (fun s => hexLoop p.count (s.load f)) ++ [10], Stop.ret)
  if f.vector = 32 then ([],.ret) else
  match route f p.guards with
  | .yielded => ([],.ret)
  | .failed => (puts p.fail,.halt 17)
  | .valid => row p.valid
  | .aborted => row p.aborted

theorem checked_interrupt {b} (h : accept b) (f : Frame) :
    (program b).map (·.run f) = some (spec f) := by
  rw [decoded h, ← interrupt_eq]
  rfl

/-- Qwords at job+24 and job+32 in the initial load image. -/
def job (image : ByteArray) (off : Nat) : Nat × Word :=
  let data := slice image off 16
  (natLE (data.take 8),BitVec.ofNat 64 (natLE (data.drop 8)))

theorem jobs {image} (h : accept image) :
    job image 0xa018 = (0x107000,0x201000) ∧ job image 0x14018 = (0x111000,0x202000) := by
  have a := slice_eq h (off := 0xa018) (bs := le 8 0x107000 ++ le 8 0x201000) (by
    unfold spans; iterate 10 apply List.Mem.tail
    exact .head _)
  have b := slice_eq h (off := 0x14018) (bs := le 8 0x111000 ++ le 8 0x202000) (by
    unfold spans; iterate 11 apply List.Mem.tail
    exact .head _)
  rw [show (le 8 0x107000 ++ le 8 0x201000).length = 16 by decide] at a
  rw [show (le 8 0x111000 ++ le 8 0x202000).length = 16 by decide] at b
  unfold job
  rw [a,b]
  exact ⟨rfl,rfl⟩

/-- Only the reporting path. Assume stable job metadata and response words,
ordered terminal exits A then B and dispatcher transfer to done. -/
def linkedPair (image : ByteArray) (a b : Option UInt8) : Option Bytes := do
  let p ← program image
  let x := p.run (exitFrame (job image 0xa018).2 a)
  let y := p.run (exitFrame (job image 0x14018).2 b)
  guard (x.2 = .ret && y.2 = .ret)
  return x.1 ++ (y.1 ++ puts p.done)

private theorem returns (s : Word) (v : Option UInt8) :
    (expected.run (exitFrame s v)).2 = .ret := by
  change (interrupt (exitFrame s v)).2 = .ret
  rw [interrupt_eq]
  cases v with
  | none => rfl
  | some v =>
    have lt : v.toNat < 2^64 := Nat.lt_trans v.toNat_lt (by decide)
    simp [spec, exitFrame, canonical, Nat.mod_eq_of_lt lt, v.toNat_lt]

theorem checked_pair {image} (h : accept image) (a b : Option UInt8) :
    linkedPair image a b = some (transcript a b) ∧
    (linkedPair image a b).bind readPair = some (a,b) := by
  have eq : linkedPair image a b = some (transcript a b) := by
    unfold linkedPair
    rw [decoded h, (jobs h).1, (jobs h).2]
    simp [returns, guard]
    rfl
  exact ⟨eq,by rw [eq]; exact paired a b⟩

/-- One finite sequence of LSR samples per character. `none` means the
whole write sequence has not completed, not that no prefix was sent. -/
def transmit (lsr : Nat → Bytes) : Nat → Bytes → Option (List (Nat × UInt8))
  | _, [] => some []
  | i, c::cs => do
    let out ← poll c (lsr i)
    return out :: (← transmit lsr (i+1) cs)

private theorem sent (lsr : Nat → Bytes) (i : Nat) (bs : Bytes)
    (ready : ∀ j, i ≤ j → j < i + bs.length → (lsr j).any (fun b => b &&& 32 != 0)) :
    transmit lsr i bs = some (bs.map (0x3f8, ·)) := by
  induction bs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons] at ready
    rw [transmit, putc, ite_eq_left (ready i (by omega) (by omega)),
      ih (i+1) (fun j lo hi => ready j (by omega) (by omega))]
    rfl

theorem wire_length (a b : Option UInt8) : (transcript a b).length = 119 := by
  have row (s : Word) (v : Option UInt8) : (interrupt (exitFrame s v)).1.length = 52 := by
    rw [interrupt_eq]
    cases v with
    | none => exact width _ 0 0
    | some v =>
      have lt : v.toNat < 2^64 := Nat.lt_trans v.toNat_lt (by decide)
      simp [spec, exitFrame, canonical, Nat.mod_eq_of_lt lt, v.toNat_lt, width]
  simp [transcript, row, terminal, show (banner true).length = 15 by decide]

theorem checked_wire {image} (h : accept image) (a b : Option UInt8) (lsr : Nat → Bytes)
    (ready : ∀ j, j < 119 → (lsr j).any (fun v => v &&& 32 != 0)) :
    (linkedPair image a b).bind (transmit lsr 0) = some ((transcript a b).map (0x3f8, ·)) := by
  rw [(checked_pair h a b).1]
  exact sent lsr 0 _ (fun j _ hj => ready j (by simpa [wire_length] using hj))

end FormLang.Backend.X64.Receipt
