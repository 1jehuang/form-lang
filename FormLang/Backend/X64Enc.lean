import FormLang.Backend.X64Sys

/-!
# The x86-64 byte encoder is correct (G1)

`X64.enc` used to be trusted. This module replaces that trust by a proof against
`dec`, an independent decoder for the instruction forms the backend emits, written
from the Intel SDM (Vol. 2, ch. 2 "Instruction Format" and the opcode tables):

* an optional `66` operand-size prefix, then an optional REX prefix `0100WRXB`;
* the opcode; register fields are extended by `REX.R` (ModRM.reg), `REX.B`
  (ModRM.rm, SIB.base, `+r` opcodes) and `REX.X` (SIB.index);
* ModRM `mod = 11`: register operand. Otherwise memory: `rm = 100` reads a SIB byte
  (index `100` without `REX.X` means no index), `mod = 00` with `rm = 101` or
  SIB base `101` is RIP-relative / disp32 and is rejected; `mod = 01` reads a disp8,
  which must be 0; `mod = 10` (disp32) is rejected;
* immediates and displacements are little-endian; `rel32` is sign-extended.

`dec` returns `none` on anything outside the subset (it is partial, not wrong).

## Results

* `enc_dec`: every well-formed `XInstr` (`XOk`: registers `< 16`, 64-bit
  constants, no `rsp` index, widths 1/2/4) encodes to bytes that `dec` reads back as
  the same instruction, with branch displacements in bytes, consuming exactly the
  encoded length, whatever bytes follow.
* `encList_dec`: for the whole image, instruction `k` of `P` is decoded at byte
  offset `pos P k`, and a branch with instruction offset `o` carries the byte
  displacement `pos P (k + o) - pos P (k + 1)`: it lands on instruction `k + o`.
* `fnCode_xok`: every instruction the backend emits is `XOk`; `object_decodes`
  combines both for `fnCode`, the bytes placed in the `.text` of `object`.

Trusted after this module: `dec` as a reading of the SDM (checked differentially
against `objdump` by `scripts/x64-dec.sh`), and the ELF container `elfObj`
(checked by `readelf` and the linking harnesses).
-/

set_option linter.deprecated false

namespace FormLang.Backend.X64
open Isa

/-! ## The decoder -/

/-- A ModRM operand. `mem b (some (i, s))` is `[b + i * 2^s]`. -/
inductive Opnd where
  | reg (r : Nat)
  | mem (base : Nat) (idx : Option (Nat × Nat))
  deriving DecidableEq

def leN : List Nat → Nat
  | [] => 0
  | b :: t => b + 256 * leN t

/-- Sign-extend a 32-bit value. -/
def s32 (n : Nat) : Int := if n < 2 ^ 31 then (n : Int) else (n : Int) - 2 ^ 32

/-- ModRM (+ SIB, + disp8 = 0): reg field, operand, bytes consumed. -/
def dModrm (rb xb bb : Nat) : List Nat → Option (Nat × Opnd × Nat)
  | [] => none
  | m :: t =>
    let md := m / 64
    let rg := 8 * rb + m / 8 % 8
    let rm := m % 8
    if md = 3 then some (rg, .reg (8 * bb + rm), 1)
    else if md = 2 then none
    else if rm = 4 then
      match t with
      | [] => none
      | s :: t2 =>
        let ix := 8 * xb + s / 8 % 8
        let idx := if ix = 4 then none else some (ix, s / 64)
        let base := 8 * bb + s % 8
        if md = 0 then (if s % 8 = 5 then none else some (rg, .mem base idx, 2))
        else match t2 with
          | d :: _ => if d = 0 then some (rg, .mem base idx, 3) else none
          | [] => none
    else if md = 0 then (if rm = 5 then none else some (rg, .mem (8 * bb + rm) none, 1))
    else match t with
      | d :: _ => if d = 0 then some (rg, .mem (8 * bb + rm) none, 2) else none
      | [] => none

/-- Memory operand without index. -/
def mNo : Option (Nat × Opnd × Nat) → Option (Nat × Nat × Nat)
  | some (rg, .mem b none, n) => some (rg, b, n)
  | _ => none

/-- Memory operand with an index: reg, base, index, scale, length. -/
def mIx : Option (Nat × Opnd × Nat) → Option (Nat × Nat × Nat × Nat × Nat)
  | some (rg, .mem b (some (i, s)), n) => some (rg, b, i, s, n)
  | _ => none

/-- Register operand: reg field, rm register, length. -/
def mReg : Option (Nat × Opnd × Nat) → Option (Nat × Nat × Nat)
  | some (rg, .reg r, n) => some (rg, r, n)
  | _ => none

def rel4 : List Nat → Option Int
  | a :: b :: c :: d :: _ => some (s32 (leN [a, b, c, d]))
  | _ => none

def imm8 : List Nat → Option Nat
  | a :: b :: c :: d :: e :: f :: g :: h :: _ => some (leN [a, b, c, d, e, f, g, h])
  | _ => none

/-- Two-byte opcodes `0F xx`. -/
def d0F (wb rb xb bb : Nat) (hx : Bool) : List Nat → Option (XInstr × Nat)
  | [] => none
  | op2 :: t2 =>
    let mr := dModrm rb xb bb t2
    if op2 = 0x84 then
      if hx then none else (rel4 t2).map fun o => (.jz o, 6)
    else if op2 = 0xAE ∧ hx = false ∧ t2.head? = some 0xF0 then some (.mfence, 3)
    else if op2 = 0x42 ∧ wb = 1 then (mReg mr).map fun (rg, r, n) => (.cmovb rg r, n + 2)
    else if op2 = 0xB6 ∧ wb = 1 then (mNo mr).map fun (rg, b, n) => (.ldz 1 rg b, n + 2)
    else if op2 = 0xB7 ∧ wb = 1 then (mNo mr).map fun (rg, b, n) => (.ldz 2 rg b, n + 2)
    else none

/-- One-byte opcodes with a ModRM byte. -/
def dRM (wb : Nat) (hx : Bool) (op : Nat) (mr : Option (Nat × Opnd × Nat)) : Option (XInstr × Nat) :=
  if op = 0x89 then
    if wb = 1 then
      match mReg mr with
      | some (rg, r, n) => some (.movR r rg, n + 1)
      | none => (mNo mr).map fun (rg, b, n) => (.st b rg, n + 1)
    else (mNo mr).map fun (rg, b, n) => (.stn 4 b rg, n + 1)
  else if op = 0x88 ∧ wb = 0 ∧ hx = true then (mNo mr).map fun (rg, b, n) => (.stn 1 b rg, n + 1)
  else if op = 0x8B then
    if wb = 1 then (mNo mr).map fun (rg, b, n) => (.ld rg b, n + 1)
    else (mNo mr).map fun (rg, b, n) => (.ldz 4 rg b, n + 1)
  else if op = 0x8D ∧ wb = 1 then
    (mIx mr).bind fun (rg, b, i, sc, n) =>
      if sc = 0 then some (.lea rg b i, n + 1)
      else if sc = 3 then some (.leaS rg b i, n + 1) else none
  else if op = 0x29 ∧ wb = 1 then (mReg mr).map fun (rg, r, n) => (.subR r rg, n + 1)
  else if op = 0x85 ∧ wb = 1 then
    (mReg mr).bind fun (rg, r, n) => if r = rg then some (.test r, n + 1) else none
  else if op = 0x31 ∧ wb = 0 then
    (mReg mr).bind fun (rg, r, n) => if r = rg then some (.zero r, n + 1) else none
  else none

/-- Operand-size prefix `p66`, REX bits `W R X B` (`hx`: a REX byte was present),
opcode and the rest. Returns the instruction and the bytes consumed from the
opcode on. -/
def dBody (p66 : Bool) (wb rb xb bb : Nat) (hx : Bool) : List Nat → Option (XInstr × Nat)
  | [] => none
  | op :: t =>
    if p66 then
      if op = 0x89 ∧ wb = 0 then (mNo (dModrm rb xb bb t)).map fun (rg, b, n) => (.stn 2 b rg, n + 1)
      else none
    else if op = 0x0F then d0F wb rb xb bb hx t
    else if 0x50 ≤ op ∧ op < 0x58 ∧ wb = 0 ∧ rb = 0 ∧ xb = 0 then some (.push (8 * bb + (op - 0x50)), 1)
    else if 0x58 ≤ op ∧ op < 0x60 ∧ wb = 0 ∧ rb = 0 ∧ xb = 0 then some (.pop (8 * bb + (op - 0x58)), 1)
    else if op = 0xC3 ∧ hx = false then some (.ret, 1)
    else if op = 0xE9 ∧ hx = false then (rel4 t).map fun o => (.jmp o, 5)
    else if 0xB8 ≤ op ∧ op < 0xC0 ∧ wb = 1 then
      (imm8 t).map fun n => (.movI (8 * bb + (op - 0xB8)) n, 9)
    else dRM wb hx op (dModrm rb xb bb t)

def isRex (b : Nat) : Prop := 0x40 ≤ b ∧ b < 0x50

instance (b : Nat) : Decidable (isRex b) := inferInstanceAs (Decidable (_ ∧ _))

def addLen (k : Nat) : Option (XInstr × Nat) → Option (XInstr × Nat)
  | some (i, n) => some (i, n + k)
  | none => none

/-- Decode one instruction: the instruction (branch displacements in bytes) and its length. -/
def dec : List Nat → Option (XInstr × Nat)
  | [] => none
  | b :: t =>
    if b = 0x66 then
      match t with
      | [] => none
      | c :: t2 =>
        if isRex c then addLen 2 (dBody true (c / 8 % 2) (c / 4 % 2) (c / 2 % 2) (c % 2) true t2)
        else addLen 1 (dBody true 0 0 0 0 false t)
    else if isRex b then addLen 1 (dBody false (b / 8 % 2) (b / 4 % 2) (b / 2 % 2) (b % 2) true t)
    else dBody false 0 0 0 0 false (b :: t)

/-! ## Well-formed instructions -/

def XOk : XInstr → Prop
  | .movI rd n => rd < 16 ∧ n < W64
  | .lea rd a b | .leaS rd a b => rd < 16 ∧ a < 16 ∧ b < 16 ∧ b ≠ 4
  | .ld a b | .st a b | .movR a b | .subR a b | .cmovb a b => a < 16 ∧ b < 16
  | .zero r | .test r | .push r | .pop r => r < 16
  | .ldz k a b | .stn k a b => (k = 1 ∨ k = 2 ∨ k = 4) ∧ a < 16 ∧ b < 16
  | .jz _ | .jmp _ | .ret | .mfence => True

/-- The instruction with its branch displacement replaced by `rel`. -/
def withRel (rel : Int) : XInstr → XInstr
  | .jz _ => .jz rel
  | .jmp _ => .jmp rel
  | i => i

/-! ## Byte-level lemmas -/

macro "arith" : tactic => `(tactic| ((repeat' split) <;> (first | omega | (exfalso; omega) |
  (simp only [Option.some.injEq, Prod.mk.injEq, Opnd.mem.injEq, Opnd.reg.injEq, reduceCtorEq, and_true, true_and]; omega))))

def mTail (reg base : Nat) : List UInt8 :=
  if base % 8 = 4 then [modrm 0 reg 4, 0x24]
  else if base % 8 = 5 then [modrm 1 reg 5, 0]
  else [modrm 0 reg base]

theorem memW_eq (pre : List UInt8) (w : Nat) (op : List UInt8) (reg base : Nat) :
    memW pre w op reg base = pre ++ [rex w reg 0 base] ++ op ++ mTail reg base := by
  simp [memW, mTail]

theorem dModrm_mem {R B reg base : Nat} (hr : reg < 16) (hb : base < 16) (hR : R = reg / 8)
    (hB : B = base / 8) (rest : List Nat) :
    dModrm R 0 B ((mTail reg base).map UInt8.toNat ++ rest) =
      some (reg, .mem base none, (mTail reg base).length) := by
  subst hR hB
  unfold mTail
  by_cases h4 : base % 8 = 4
  · simp [h4, modrm, dModrm]; arith
  · by_cases h5 : base % 8 = 5
    · simp [h5, modrm, dModrm]; arith
    · simp [h4, h5, modrm, dModrm]; arith

theorem dModrm_reg {R X B reg rm : Nat} (hr : reg < 16) (hb : rm < 16) (hR : R = reg / 8)
    (hB : B = rm / 8) (rest : List Nat) :
    dModrm R X B ((modrm 3 reg rm).toNat :: rest) = some (reg, .reg rm, 1) := by
  subst hR hB; simp [modrm, dModrm]; arith

def sibT (reg base idx sc : Nat) : List UInt8 :=
  let sib := (64 * sc + 8 * (idx % 8) + base % 8).toUInt8
  if base % 8 = 5 then [modrm 1 reg 4, sib, 0] else [modrm 0 reg 4, sib]

theorem dModrm_sib {R X B reg base idx sc : Nat} (hr : reg < 16) (hb : base < 16) (hi : idx < 16)
    (h4 : idx ≠ 4) (hs : sc ≤ 3) (hR : R = reg / 8) (hX : X = idx / 8) (hB : B = base / 8)
    (rest : List Nat) :
    dModrm R X B ((sibT reg base idx sc).map UInt8.toNat ++ rest) =
      some (reg, .mem base (some (idx, sc)), (sibT reg base idx sc).length) := by
  subst hR hX hB
  unfold sibT
  by_cases h5 : base % 8 = 5
  · simp [h5, modrm, dModrm]; arith
  · simp [h5, modrm, dModrm]; arith

theorem rex_toNat (w r x b : Nat) (hw : w ≤ 1) (hr : r < 16) (hx : x < 16) (hb : b < 16) :
    (rex w r x b).toNat = 64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8 := by
  simp [rex]; omega

theorem dec_rex (w r x b : Nat) (hw : w ≤ 1) (hr : r < 16) (hx : x < 16) (hb : b < 16)
    (t : List Nat) :
    dec ((rex w r x b).toNat :: t) = addLen 1 (dBody false w (r / 8) (x / 8) (b / 8) true t) := by
  rw [rex_toNat w r x b hw hr hx hb]
  simp only [dec, isRex, show ¬ (64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8 = 102) by omega,
    show (64 ≤ 64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8 ∧
      64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8 < 80) by omega, if_true, if_false]
  simp only [and_self, ite_true]
  rw [show (64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8) / 8 % 2 = w by omega,
    show (64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8) / 4 % 2 = r / 8 by omega,
    show (64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8) / 2 % 2 = x / 8 by omega,
    show (64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8) % 2 = b / 8 by omega]

theorem dec_66rex (w r x b : Nat) (hw : w ≤ 1) (hr : r < 16) (hx : x < 16) (hb : b < 16)
    (t : List Nat) :
    dec (0x66 :: (rex w r x b).toNat :: t) =
      addLen 2 (dBody true w (r / 8) (x / 8) (b / 8) true t) := by
  rw [rex_toNat w r x b hw hr hx hb]
  simp only [dec, isRex, show (64 ≤ 64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8 ∧
      64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8 < 80) by omega, if_true]
  rw [show (64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8) / 8 % 2 = w by omega,
    show (64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8) / 4 % 2 = r / 8 by omega,
    show (64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8) / 2 % 2 = x / 8 by omega,
    show (64 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8) % 2 = b / 8 by omega]
  simp only [and_self, ite_true]

theorem dec_plain (b : Nat) (t : List Nat) (h1 : b ≠ 0x66) (h2 : ¬ (0x40 ≤ b ∧ b < 0x50)) :
    dec (b :: t) = dBody false 0 0 0 0 false (b :: t) := by
  simp only [dec, isRex, h1, h2, if_false]

/-- `le` unfolds digit by digit. -/
theorem shr_succ (n i : Nat) : n >>> (8 * (i + 1)) = (n / 256) >>> (8 * i) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]

theorem le_succ (n w : Nat) : le n (w + 1) = (n % 256).toUInt8 :: le (n / 256) w := by
  simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [shr_succ]

theorem leN_le (n w : Nat) : leN ((le n w).map UInt8.toNat) = n % 256 ^ w := by
  induction w generalizing n with
  | zero => simp [le, leN, Nat.mod_one]
  | succ w ih =>
    rw [le_succ, List.map_cons, leN, ih, Nat.pow_succ, Nat.mul_comm (256 ^ w) 256, Nat.mod_mul]
    simp

theorem le_len (n w : Nat) : (le n w).length = w := by simp [le]

theorem imm8_app (L rest : List Nat) (h : L.length = 8) : imm8 (L ++ rest) = some (leN L) := by
  match L, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem rel4_app (L rest : List Nat) (h : L.length = 4) : rel4 (L ++ rest) = some (s32 (leN L)) := by
  match L, h with
  | [_, _, _, _], _ => rfl

theorem s32_leI (v : Int) (h : fits32 v = true) :
    s32 (leN ((leI v 4).map UInt8.toNat)) = v := by
  simp only [leI, leN_le]
  simp [fits32] at h
  unfold s32
  split <;> omega


theorem u8 (n : Nat) : (n.toUInt8).toNat = n % 256 := by simp

macro "bytes" : tactic => `(tactic| simp only [List.map_append, List.map_cons, List.map_nil,
  List.cons_append, List.nil_append, List.append_assoc, List.length_append, List.length_cons,
  List.length_nil, UInt8.toNat_ofNat, u8])

macro "body" : tactic => `(tactic| simp (disch := omega) only [dBody, d0F, dRM, if_pos, if_neg,
  Bool.false_eq_true, ite_false, ite_true, and_true, true_and, and_false, false_and, and_self,
  reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff])


theorem dec_memW (w : Nat) (op : List UInt8) (reg base : Nat) (hw : w ≤ 1) (hr : reg < 16)
    (hb : base < 16) (rest : List Nat) :
    dec ((memW [] w op reg base).map UInt8.toNat ++ rest) = addLen 1 (dBody false w (reg / 8) 0 (base / 8)
      true (op.map UInt8.toNat ++ (mTail reg base).map UInt8.toNat ++ rest)) := by
  rw [memW_eq]; bytes; rw [dec_rex w reg 0 base hw hr (by omega) hb]; try simp

theorem len_memW (w : Nat) (op : List UInt8) (reg base : Nat) :
    (memW [] w op reg base).length = 1 + op.length + (mTail reg base).length := by
  rw [memW_eq]; simp; omega

theorem dec_rr (w : Nat) (op : List UInt8) (reg rm : Nat) (hw : w ≤ 1) (hr : reg < 16)
    (hb : rm < 16) (rest : List Nat) :
    dec ((rr w op reg rm).map UInt8.toNat ++ rest) = addLen 1 (dBody false w (reg / 8) 0 (rm / 8)
      true (op.map UInt8.toNat ++ (modrm 3 reg rm).toNat :: rest)) := by
  simp only [rr]; bytes; rw [dec_rex w reg 0 rm hw hr (by omega) hb]; try simp

set_option maxHeartbeats 300000 in
theorem enc_dec {rel : Int} {i : XInstr} {bs : List UInt8} (hi : XOk i) (h : enc rel i = .ok bs)
    (rest : List Nat) : dec (bs.map UInt8.toNat ++ rest) = some (withRel rel i, bs.length) := by
  cases i with
  | ld rd ra =>
    obtain ⟨hd, ha⟩ := hi; simp only [enc, Except.ok.injEq] at h; subst h
    rw [memB, dec_memW 1 _ rd ra (by omega) hd ha]; bytes; body
    rw [dModrm_mem hd ha rfl rfl]; simp [mNo, addLen, withRel, len_memW] <;> omega
  | st ra rs =>
    obtain ⟨ha, hs⟩ := hi; simp only [enc, Except.ok.injEq] at h; subst h
    rw [memB, dec_memW 1 _ rs ra (by omega) hs ha]; bytes; body
    rw [dModrm_mem hs ha rfl rfl]; simp [mNo, mReg, addLen, withRel, len_memW] <;> omega
  | movR rd rs =>
    obtain ⟨hd, hs⟩ := hi; simp only [enc, Except.ok.injEq] at h; subst h
    rw [dec_rr 1 _ rs rd (by omega) hs hd]; bytes; body
    rw [dModrm_reg hs hd rfl rfl]; simp [mNo, mReg, addLen, withRel, rr]
  | subR rd rs =>
    obtain ⟨hd, hs⟩ := hi; simp only [enc, Except.ok.injEq] at h; subst h
    rw [dec_rr 1 _ rs rd (by omega) hs hd]; bytes; body
    rw [dModrm_reg hs hd rfl rfl]; simp [mNo, mReg, addLen, withRel, rr]
  | cmovb rd rs =>
    obtain ⟨hd, hs⟩ := hi; simp only [enc, Except.ok.injEq] at h; subst h
    rw [dec_rr 1 _ rd rs (by omega) hd hs]; bytes; body
    rw [dModrm_reg hd hs rfl rfl]; simp [mNo, mReg, addLen, withRel, rr]
  | test r =>
    have hr : r < 16 := hi; simp only [enc, Except.ok.injEq] at h; subst h
    rw [dec_rr 1 _ r r (by omega) hr hr]; bytes; body
    rw [dModrm_reg hr hr rfl rfl]; simp [mNo, mReg, addLen, withRel, rr]
  | zero r =>
    have hr : r < 16 := hi; simp only [enc, Except.ok.injEq] at h; subst h
    by_cases h8 : r ≥ 8
    · simp only [h8, if_true]; bytes
      rw [dec_rex 0 r 0 r (by omega) hr (by omega) hr]; body
      rw [dModrm_reg hr hr rfl rfl]; simp [mReg, addLen, withRel]
    · simp only [h8, if_false]; bytes
      rw [dec_plain _ _ (by decide) (by decide)]; body
      rw [dModrm_reg hr hr (by omega) (by omega)]; simp [mReg, withRel]
  | lea rd a b =>
    obtain ⟨hd, ha, hb, h4⟩ := hi; simp only [enc, leaSib, h4, if_false, Except.ok.injEq] at h; subst h
    bytes
    rw [dec_rex 1 rd b a (by omega) hd hb ha]; body
    have := dModrm_sib (sc := 0) hd ha hb h4 (by omega) rfl rfl rfl rest
    simp only [sibT] at this
    by_cases h5 : a % 8 = 5 <;> simp only [h5, if_true, if_false] at this ⊢ <;> bytes <;>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, UInt8.toNat_ofNat,
        u8] at this <;> rw [this] <;> simp [mIx, addLen, withRel]
  | leaS rd a b =>
    obtain ⟨hd, ha, hb, h4⟩ := hi; simp only [enc, leaSib, h4, if_false, Except.ok.injEq] at h; subst h
    bytes
    rw [dec_rex 1 rd b a (by omega) hd hb ha]; body
    have := dModrm_sib (sc := 3) hd ha hb h4 (by omega) rfl rfl rfl rest
    simp only [sibT] at this
    by_cases h5 : a % 8 = 5 <;> simp only [h5, if_true, if_false] at this ⊢ <;> bytes <;>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, UInt8.toNat_ofNat,
        u8] at this <;> rw [this] <;> simp [mIx, addLen, withRel]
  | movI rd n =>
    obtain ⟨hd, hn⟩ := hi; simp only [enc, Except.ok.injEq] at h; subst h
    bytes
    rw [dec_rex 1 0 0 rd (by omega) (by omega) (by omega) hd]; body
    rw [imm8_app _ _ (by simp [le_len]), leN_le]
    simp [addLen, withRel, le_len, Nat.mod_eq_of_lt (show n < 2 ^ 64 by simpa [W64] using hn)]
    omega
  | push r =>
    have hr : r < 16 := hi; simp only [enc, pushPop, Except.ok.injEq] at h; subst h
    by_cases h8 : r ≥ 8
    · simp only [h8, if_true]; bytes
      rw [show 65 % 2 ^ 8 = (rex 0 0 0 r).toNat by simp [rex]; omega,
        dec_rex 0 0 0 r (by omega) (by omega) (by omega) hr]; body
      simp [addLen, withRel] <;> omega
    · simp only [h8, if_false]; bytes
      rw [dec_plain _ _ (by omega) (by omega)]; body
      simp [withRel] <;> omega
  | pop r =>
    have hr : r < 16 := hi; simp only [enc, pushPop, Except.ok.injEq] at h; subst h
    by_cases h8 : r ≥ 8
    · simp only [h8, if_true]; bytes
      rw [show 65 % 2 ^ 8 = (rex 0 0 0 r).toNat by simp [rex]; omega,
        dec_rex 0 0 0 r (by omega) (by omega) (by omega) hr]; body
      simp [addLen, withRel] <;> omega
    · simp only [h8, if_false]; bytes
      rw [dec_plain _ _ (by omega) (by omega)]; body
      simp [withRel] <;> omega
  | mfence =>
    cases h
    rfl
  | ret =>
    simp only [enc, Except.ok.injEq] at h; subst h
    bytes; rw [dec_plain _ _ (by decide) (by decide)]; body; simp [withRel]
  | jz o =>
    simp only [enc] at h; split at h
    · next hf =>
      simp only [Except.ok.injEq] at h; subst h; bytes
      rw [dec_plain _ _ (by decide) (by decide)]; body
      rw [rel4_app _ _ (by simp [leI, le_len]), s32_leI _ hf]; simp [withRel, leI, le_len]
    · cases h
  | jmp o =>
    simp only [enc] at h; split at h
    · next hf =>
      simp only [Except.ok.injEq] at h; subst h; bytes
      rw [dec_plain _ _ (by decide) (by decide)]; body
      rw [rel4_app _ _ (by simp [leI, le_len]), s32_leI _ hf]; simp [withRel, leI, le_len]
    · cases h
  | ldz k rd ra =>
    obtain ⟨hk, hd, ha⟩ := hi
    rcases hk with rfl | rfl | rfl <;> simp only [enc, Except.ok.injEq] at h <;> subst h
    · rw [memB, dec_memW 1 _ rd ra (by omega) hd ha]; bytes; body
      rw [dModrm_mem hd ha rfl rfl]; simp [mNo, addLen, withRel, len_memW] <;> omega
    · rw [memB, dec_memW 1 _ rd ra (by omega) hd ha]; bytes; body
      rw [dModrm_mem hd ha rfl rfl]; simp [mNo, addLen, withRel, len_memW] <;> omega
    · rw [dec_memW 0 _ rd ra (by omega) hd ha]; bytes; body
      rw [dModrm_mem hd ha rfl rfl]; simp [mNo, addLen, withRel, len_memW] <;> omega
  | stn k ra rs =>
    obtain ⟨hk, ha, hs⟩ := hi
    rcases hk with rfl | rfl | rfl <;> simp only [enc, Except.ok.injEq] at h <;> subst h
    · rw [dec_memW 0 _ rs ra (by omega) hs ha]; bytes; body
      rw [dModrm_mem hs ha rfl rfl]; simp [mNo, mReg, addLen, withRel, len_memW] <;> omega
    · rw [memW_eq]; bytes
      rw [dec_66rex 0 rs 0 ra (by omega) hs (by omega) ha]; body
      rw [dModrm_mem hs ha rfl rfl]; simp [mNo, addLen, withRel] <;> omega
    · rw [dec_memW 0 _ rs ra (by omega) hs ha]; bytes; body
      rw [dModrm_mem hs ha rfl rfl]; simp [mNo, mReg, addLen, withRel, len_memW] <;> omega

/-! ## The whole image -/

theorem enc_rel_k (rel : Int) (k a b : Nat) :
    enc rel (.ldz k a b) = enc 0 (.ldz k a b) ∧ enc rel (.stn k a b) = enc 0 (.stn k a b) := by
  by_cases h1 : k = 1; · subst h1; exact ⟨rfl, rfl⟩
  by_cases h2 : k = 2; · subst h2; exact ⟨rfl, rfl⟩
  by_cases h4 : k = 4; · subst h4; exact ⟨rfl, rfl⟩
  simp [enc, h1, h2, h4]

theorem enc_rel (rel : Int) (i : XInstr) (h : ∀ o, i ≠ .jz o ∧ i ≠ .jmp o) :
    enc rel i = enc 0 i := by
  cases i
  case ldz k a b => exact (enc_rel_k rel k a b).1
  case stn k a b => exact (enc_rel_k rel k a b).2
  all_goals first | rfl | simp at h

theorem enc_len {rel : Int} {i : XInstr} {bs : List UInt8} (h : enc rel i = .ok bs) :
    blen i = bs.length := by
  cases i
  case jz o => simp only [enc] at h; split at h <;> cases h; simp [blen, enc, fits32, leI, le_len]
  case jmp o => simp only [enc] at h; split at h <;> cases h; simp [blen, enc, fits32, leI, le_len]
  all_goals (unfold blen; rw [enc_rel rel _ (by simp)] at h; rw [h])

theorem encFrom_spec (P : List XInstr) : ∀ (L : List XInstr) (k : Nat) (B : List UInt8),
    encFrom P k L = .ok B → B.length = (L.map blen).sum ∧
    ∀ j (hj : j < L.length), brOk P (k + j) L[j] = true ∧ ∃ bs post,
      B.drop ((L.take j).map blen).sum = bs ++ post ∧ enc (relAt P (k + j) L[j]) L[j] = .ok bs
  | [], k, B, h => by simp [encFrom] at h; subst h; simp
  | i :: L, k, B, h => by
    simp only [encFrom, bind, Except.bind] at h
    by_cases hb : brOk P k i = true
    · simp only [hb, Bool.not_true, Bool.false_eq_true, if_false, pure, Except.pure] at h
      split at h; · cases h
      rename_i b0 hb0
      split at h; · cases h
      rename_i R hR
      cases h
      obtain ⟨ih1, ih2⟩ := encFrom_spec P L (k + 1) R hR
      have hl := enc_len hb0
      refine ⟨by simp [ih1, hl], ?_⟩
      intro j hj
      cases j with
      | zero => exact ⟨by simpa using hb, b0, R, by simp, by simpa using hb0⟩
      | succ j =>
        obtain ⟨g1, bs, post, g2, g3⟩ := ih2 j (by simp at hj; omega)
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 j] using g1, bs, post, ?_,
          by simpa [Nat.add_assoc, Nat.add_comm 1 j] using g3⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        rw [hl, List.drop_append]; simp [List.map_take] at g2; simp [g2]
    · simp [hb, throw, throwThe, MonadExceptOf.throw] at h

/-- **The encoder is correct (G1).** If `encFrom P 0 P` produces the byte image `B`
of a well-formed `P`: `B` has length `bpos P |P|`, and at byte offset `bpos P k`
the SDM decoder reads exactly instruction `k` (branches with their byte
displacement `relAt`), consuming its `blen`. Branch targets are in `[0, |P|]`, so
the displacement of `jz o`/`jmp o` at `k` reaches the first byte of instruction
`k + o` (`relAt_target`). -/
theorem encodeAll_dec {P : List XInstr} {B : List UInt8} (hB : encFrom P 0 P = .ok B)
    (hok : ∀ i ∈ P, XOk i) :
    B.length = bpos P P.length ∧ ∀ k (hk : k < P.length),
      dec ((B.map UInt8.toNat).drop (bpos P k)) = some (withRel (relAt P k P[k]) P[k], blen P[k]) ∧
      brOk P k P[k] = true := by
  obtain ⟨h1, h2⟩ := encFrom_spec P P 0 B hB
  refine ⟨by simp [h1, bpos], fun k hk => ?_⟩
  obtain ⟨g1, bs, post, g2, g3⟩ := h2 k hk
  simp only [Nat.zero_add] at g1 g3
  refine ⟨?_, g1⟩
  rw [← List.map_drop, show bpos P k = ((P.take k).map blen).sum from rfl, g2, List.map_append,
    enc_dec (hok _ (List.getElem_mem hk)) g3, enc_len g3]

theorem relAt_target {P : List XInstr} {k : Nat} {o : Int} {i : XInstr}
    (hi : i = .jz o ∨ i = .jmp o) (hb : brOk P k i = true) :
    0 ≤ (k : Int) + o ∧ (k : Int) + o ≤ P.length ∧
      (bpos P (k + 1) : Int) + relAt P k i = bpos P ((k : Int) + o).toNat := by
  rcases hi with rfl | rfl <;> simp [brOk, relAt] at hb ⊢ <;> omega

/-! ## Everything the backend emits is well formed -/

theorem home_lt {r q : Nat} (h : homeO r = some q) : q < 16 ∧ q ≠ 4 := by
  obtain ⟨h1, h2, -⟩ := homeO_ne h; exact ⟨h1, h2⟩

theorem lowerB_xok {b : Basic} {L : List XInstr} (h : lowerB b = .ok L) : ∀ i ∈ L, XOk i := by
  cases b with
  | li rd n =>
    obtain ⟨hn, q, hq, rfl⟩ := lowerB_li h
    simp [XOk, (home_lt hq).1, W64]; exact hn
  | add rd a b =>
    obtain ⟨qd, qa, qb, hd, ha, hb, rfl⟩ := lowerB_add h
    simp [XOk, (home_lt hd).1, (home_lt ha).1, (home_lt hb).1, (home_lt hb).2]
  | sub rd a b =>
    obtain ⟨qd, qa, qb, hd, ha, hb, rfl⟩ := lowerB_sub h
    simp [XOk, (home_lt hd).1, (home_lt ha).1, (home_lt hb).1, T, U]
  | ld rd ra =>
    obtain ⟨qd, qa, hd, ha, rfl⟩ := lowerB_ld h
    simp [XOk, (home_lt hd).1, (home_lt ha).1, (home_lt ha).2, T, GP]
  | st ra rs =>
    obtain ⟨qa, qs, ha, hs, rfl⟩ := lowerB_st h
    simp [XOk, (home_lt hs).1, (home_lt ha).1, (home_lt ha).2, T, GP]
  | fence => simp [lowerB_fence h, XOk]
  | ldw k rd ra =>
    obtain ⟨qd, qa, hd, ha, rfl⟩ := lowerB_ldw h
    cases k <;> simp [XOk, SW.bytes, (home_lt hd).1, (home_lt ha).1, (home_lt ha).2, T, GP]
  | stw k ra rs =>
    obtain ⟨qa, qs, ha, hs, rfl⟩ := lowerB_stw h
    cases k <;> simp [XOk, SW.bytes, (home_lt hs).1, (home_lt ha).1, (home_lt ha).2, T, GP]

theorem lowerI_xok {C : List Instr} {pc : Nat} {i : Instr} {L : List XInstr}
    (h : lowerI C pc i = .ok L) : ∀ x ∈ L, XOk x := by
  cases i with
  | basic b => exact lowerB_xok h
  | bz r d =>
    obtain ⟨q, o, hq, -, rfl⟩ := lowerI_bz h
    simp [XOk, (home_lt hq).1]
  | jmp d =>
    obtain ⟨o, -, rfl⟩ := lowerI_jmp h
    simp [XOk]

theorem lowerFrom_xok (C : List Instr) (tail : List XInstr) (ht : ∀ x ∈ tail, XOk x) :
    ∀ (L : List Instr) (k : Nat) (P : List XInstr), lowerFrom C tail k L = .ok P → ∀ x ∈ P, XOk x
  | [], k, P, h => by simp [lowerFrom] at h; subst h; exact ht
  | i :: L, k, P, h => by
    simp only [lowerFrom, bind, Except.bind] at h
    split at h; · cases h
    rename_i b0 hb0
    split at h; · cases h
    rename_i R hR
    simp [pure, Except.pure] at h; subst h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact lowerI_xok hb0 x hx
    · exact lowerFrom_xok C tail ht L (k + 1) R hR x hx

/-- Every instruction of `fnCode` is well formed. -/
theorem fnCode_xok {C : List Instr} {base : Nat} {P : List XInstr} (h : fnCode C base = .ok P) :
    ∀ x ∈ P, XOk x := by
  simp only [fnCode, bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hb
    split at h; · cases h
    rename_i body hbody
    simp [pure, Except.pure] at h; subst h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp [pro, saved] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [XOk, GP]
      exact Nat.lt_of_not_le hb
    · refine lowerFrom_xok C _ ?_ C 0 body hbody x hx
      intro y hy; simp [epi, saved] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [XOk]

/-- **`fnCode` bytes decode to `fnCode`.** For the image `P = fnCode C base` and its
bytes `B` (the `.text` of `object`): instruction `k` of `P` is decoded at byte
offset `bpos P k`, with every branch landing on its target instruction. -/
theorem object_decodes {C : List Instr} {base : Nat} {P : List XInstr} {B : List UInt8}
    (hP : fnCode C base = .ok P) (hB : encFrom P 0 P = .ok B) :
    B.length = bpos P P.length ∧ ∀ k (hk : k < P.length),
      dec ((B.map UInt8.toNat).drop (bpos P k)) = some (withRel (relAt P k P[k]) P[k], blen P[k]) ∧
      brOk P k P[k] = true :=
  encodeAll_dec hB (fnCode_xok hP)

theorem encodeAll_ok {P : List XInstr} {B : ByteArray} (h : encodeAll P = .ok B) :
    ∃ L, encFrom P 0 P = .ok L ∧ B = ⟨L.toArray⟩ := by
  simp only [encodeAll, bind, Except.bind] at h
  split at h; · cases h
  rename_i L hL
  simp [pure, Except.pure] at h
  exact ⟨L, hL, h.symm⟩

/-- `object` places exactly the bytes of `encFrom (fnCode C base)` in `.text`. -/
theorem object_text {sym : String} {C : List Instr} {base : Nat} {o : ByteArray}
    (h : object sym C base = .ok o) :
    ∃ P L, fnCode C base = .ok P ∧ encFrom P 0 P = .ok L ∧ o = elfObj sym ⟨L.toArray⟩ := by
  simp only [object, bind, Except.bind] at h
  split at h; · cases h
  rename_i P hP
  split at h; · cases h
  rename_i B hB
  simp [pure, Except.pure] at h
  obtain ⟨L, hL, rfl⟩ := encodeAll_ok hB
  exact ⟨P, L, hP, hL, h.symm⟩

/-! ## Mutant controls

Each mutant is a plausible encoder bug. `dec` reads its bytes as a different
instruction or rejects them, so `enc_dec` fails for a mutated `enc`. Registers:
`rsi = 6`, `rdi = 7`, `rbp = 5`, `r12 = 12`, `r13 = 13`, `r14 = 14`. -/

def bytesOf (l : List UInt8) : List Nat := l.map UInt8.toNat

/-- Neither LFENCE nor SFENCE is the required full memory fence. -/
theorem mutant_mfence : dec [0x0F, 0xAE, 0xE8] = none ∧ dec [0x0F, 0xAE, 0xF8] = none ∧
    dec [0x0F, 0xAE] = none := by decide
/-- ModRM reg/rm swapped in a store. -/
theorem mutant_st_swap : dec (bytesOf (memB [0x89] 14 6)) ≠ some (.st 14 6, 3) := by decide
/-- `REX.W` dropped from a 64-bit load: a 32-bit zero-extending load. -/
theorem mutant_ld_w0 : dec (bytesOf (memW [] 0 [0x8B] 7 14)) = some (.ldz 4 7 14, 3) := by decide
/-- `66` dropped from a 16-bit store: a 32-bit store. -/
theorem mutant_stn2_no66 : dec (bytesOf (memW [] 0 [0x89] 6 14)) = some (.stn 4 14 6, 3) := by decide
/-- REX dropped from a byte store of `sil`: the bytes mean `dh`, rejected. -/
theorem mutant_stn1_norex : dec [0x88, 0x36] = none := by decide
/-- SIB scale 4 instead of 8. -/
theorem mutant_leaS_scale : dec (bytesOf ([rex 1 14 6 15, 0x8D, modrm 0 14 4,
    (64 * 2 + 8 * (6 % 8) + 15 % 8).toUInt8])) = none := by decide
/-- Base `r13` without the disp8: RIP-relative, rejected. -/
theorem mutant_r13_mod0 : dec (bytesOf [rex 1 7 0 13, 0x8B, modrm 0 7 13]) = none := by decide
/-- `push r12` without `REX.B` is `push rsp`. -/
theorem mutant_push_norex : dec [0x50 + 4] = some (.push 4, 1) := by decide
/-- A 32-bit immediate where 64 bits are needed reads 4 bytes of the next instruction. -/
theorem mutant_movI_imm32 :
    dec (bytesOf ([rex 1 0 0 0, 0xB8] ++ le 5 4 ++ [0xC3, 0, 0, 0])) ≠ some (.movI 0 5, 10) := by
  decide

end FormLang.Backend.X64
