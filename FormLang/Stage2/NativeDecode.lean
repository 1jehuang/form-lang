import FormLang.Backend.Rv64Proof

namespace FormLang.Stage2.NativeDecode
open Isa Backend.Rv64

def Encodable : RInstr → Prop
  | .addi d s x | .addiw d s x => d < 32 ∧ s < 32 ∧ -2048 ≤ x ∧ x < 2048
  | .slli d s n => d < 32 ∧ s < 32 ∧ n < 64
  | .ld d s | .sd d s => d < 32 ∧ s < 32
  | .beq d s x => d < 32 ∧ s < 32 ∧ -1024 ≤ x ∧ x < 1024
  | .lui d x => d < 32 ∧ -524288 ≤ x ∧ x < 524288
  | .add d a b | .sub d a b | .sltu d a b | .and d a b => d < 32 ∧ a < 32 ∧ b < 32
  | .j x => -262144 ≤ x ∧ x < 262144
  | .sfence | .ecall => True

private def signed (x half : Nat) : Int := if x < half then x else (x : Int) - 2 * half

private def parse (w : Nat) : RInstr :=
  let op := w % 128
  let d := w / 128 % 32
  let f := w / 4096 % 8
  let a := w / 32768 % 32
  let b := w / 1048576 % 32
  let i := signed (w / 1048576) 2048
  if op = 19 then if f = 0 then .addi d a i else .slli d a (w / 1048576 % 64)
  else if op = 27 then .addiw d a i
  else if op = 55 then .lui d (signed (w / 4096) 524288)
  else if op = 51 then
    if f = 3 then .sltu d a b else if f = 7 then .and d a b
    else if w / 33554432 = 0 then .add d a b else .sub d a b
  else if op = 3 then .ld d a
  else if op = 35 then .sd b a
  else if op = 99 then .beq a b (signed (w / 2147483648 * 4096 + w / 128 % 2 * 2048 +
    w / 33554432 % 64 * 32 + w / 256 % 16 * 2) 4096 / 4)
  else if op = 111 then .j (signed (w / 2147483648 * 1048576 + w / 4096 % 256 * 4096 +
    w / 1048576 % 2 * 2048 + w / 2097152 % 1024 * 2) 1048576 / 4)
  else if w = ecall then .ecall else .sfence

/-- Reject opcodes, reserved fields and alignment outside the emitted subset. -/
def decode (w : Nat) : Option RInstr :=
  let i := parse w
  if i.encode = w then some i else none

private theorem pack {x y n : Nat} (h : y < 2^n) :
    x <<< n ||| y = x * 2^n + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

private theorem parse_i {d a f op : Nat} {x : Int} (hd : d < 32) (ha : a < 32)
    (hf : f < 8) (hop : op < 128) :
    let w := iType x a f d op
    w % 128 = op ∧ w / 128 % 32 = d ∧ w / 4096 % 8 = f ∧ w / 32768 % 32 = a ∧
    w / 1048576 = bits x 12 := by
  simp only [iType, Nat.or_assoc]
  simp (disch := omega) only [pack]
  omega

private theorem parse_r {d a b f g op : Nat} (hd : d < 32) (ha : a < 32)
    (hb : b < 32) (hf : f < 8) (hop : op < 128) :
    let w := rType g b a f d op
    w % 128 = op ∧ w / 128 % 32 = d ∧ w / 4096 % 8 = f ∧ w / 32768 % 32 = a ∧
    w / 1048576 % 32 = b ∧ w / 33554432 = g := by
  simp only [rType, Nat.or_assoc]
  simp (disch := omega) only [pack]
  omega

private theorem parse_b {a b : Nat} {x : Int} (ha : a < 32) (hb : b < 32)
    (hx : -1024 ≤ x) (hy : x < 1024) : parse (beq a b (4*x)) = .beq a b x := by
  let w := beq a b (4*x)
  have unpack {u v r t : Nat} (hu : u < 2) (hv : v < 64) (hr : r < 16) (ht : t < 2) :
      let w : Nat := u <<< 31 ||| v <<< 25 ||| b <<< 20 ||| a <<< 15 ||| 0 <<< 12 |||
        r <<< 8 ||| t <<< 7 ||| 99
      w % 128 = 99 ∧ w / 32768 % 32 = a ∧ w / 1048576 % 32 = b ∧
      w / 2147483648 * 4096 + w / 128 % 2 * 2048 + w / 33554432 % 64 * 32 +
        w / 256 % 16 * 2 = u * 4096 + t * 2048 + v * 32 + r * 2 := by
    intro w
    have hw : w = u <<< 31 ||| v <<< 25 ||| b <<< 20 ||| a <<< 15 ||| 0 <<< 12 |||
        r <<< 8 ||| t <<< 7 ||| 99 := rfl
    simp only [Nat.or_assoc] at hw
    simp (disch := omega) only [pack] at hw
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show w / 2147483648 = u by omega,
        show w / 128 % 2 = t by omega,
        show w / 33554432 % 64 = v by omega,
        show w / 256 % 16 = r by omega]
  have fields : w % 128 = 99 ∧ w / 32768 % 32 = a ∧ w / 1048576 % 32 = b ∧
      w / 2147483648 * 4096 + w / 128 % 2 * 2048 + w / 33554432 % 64 * 32 +
        w / 256 % 16 * 2 = bits (4*x) 13 := by
    simp only [w, beq, bType, Nat.and_one_is_mod]
    rw [show (63 : Nat) = 2^6-1 by decide, show (15 : Nat) = 2^4-1 by decide]
    simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    let z := bits (4*x) 13
    have reconstruction : z / 4096 % 2 * 4096 + z / 2048 % 2 * 2048 + z / 32 % 64 * 32 + z / 2 % 16 * 2 = z := by
      have hz : z < 8192 := by unfold z bits; omega
      have even : z % 2 = 0 := by unfold z bits; omega
      rw [show z / 4096 % 2 = z / 4096 by omega,
          show z / 2048 % 2 = z / 2048 - z / 4096 * 2 by omega,
          show z / 32 % 64 = z / 32 - z / 2048 * 64 by omega,
          show z / 2 % 16 = z / 2 - z / 32 * 16 by omega]
      omega
    have raw := (unpack (u := z / 4096 % 2) (v := z / 32 % 64) (r := z / 2 % 16) (t := z / 2048 % 2) (by omega) (by omega) (by omega) (by omega))
    dsimp only at raw
    rw [reconstruction] at raw
    exact raw
  change parse w = _
  obtain ⟨op, ra, rb, imm⟩ := fields
  simp [parse, op, ra, rb, imm, signed, bits]
  clear op ra rb imm unpack
  split <;> omega

private theorem parse_j {x : Int} (hx : -262144 ≤ x) (hy : x < 262144) :
    parse (jal 0 (4*x)) = .j x := by
  let w := jal 0 (4*x)
  have unpack {u v r t : Nat} (hu : u < 2) (hv : v < 1024) (hr : r < 2) (ht : t < 256) :
      let w : Nat := u <<< 31 ||| v <<< 21 ||| r <<< 20 ||| t <<< 12 ||| 0 <<< 7 ||| 111
      w % 128 = 111 ∧ w / 2147483648 * 1048576 + w / 4096 % 256 * 4096 +
      w / 1048576 % 2 * 2048 + w / 2097152 % 1024 * 2 = u * 1048576 + t * 4096 + r * 2048 + v * 2 := by
    intro w
    have hw : w = u <<< 31 ||| v <<< 21 ||| r <<< 20 ||| t <<< 12 ||| 0 <<< 7 ||| 111 := rfl
    simp only [Nat.or_assoc] at hw
    simp (disch := omega) only [pack] at hw
    refine ⟨by omega, ?_⟩
    rw [show w / 2147483648 = u by omega,
        show w / 4096 % 256 = t by omega,
        show w / 1048576 % 2 = r by omega,
        show w / 2097152 % 1024 = v by omega]
  have fields : w % 128 = 111 ∧ w / 2147483648 * 1048576 + w / 4096 % 256 * 4096 +
      w / 1048576 % 2 * 2048 + w / 2097152 % 1024 * 2 = bits (4*x) 21 := by
    simp only [w, jal, jType, Nat.and_one_is_mod]
    rw [show (1023 : Nat) = 2^10-1 by decide, show (255 : Nat) = 2^8-1 by decide]
    simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    let z := bits (4*x) 21
    have reconstruction : z / 1048576 % 2 * 1048576 + z / 4096 % 256 * 4096 + z / 2048 % 2 * 2048 + z / 2 % 1024 * 2 = z := by
      have hz : z < 2097152 := by unfold z bits; omega
      have even : z % 2 = 0 := by unfold z bits; omega
      rw [show z / 1048576 % 2 = z / 1048576 by omega,
          show z / 4096 % 256 = z / 4096 - z / 1048576 * 256 by omega,
          show z / 2048 % 2 = z / 2048 - z / 4096 * 2 by omega,
          show z / 2 % 1024 = z / 2 - z / 2048 * 1024 by omega]
      omega
    have raw := (unpack (u := z / 1048576 % 2) (v := z / 2 % 1024) (r := z / 2048 % 2) (t := z / 4096 % 256) (by omega) (by omega) (by omega) (by omega))
    dsimp only at raw
    rw [reconstruction] at raw
    exact raw
  change parse w = _
  obtain ⟨op, imm⟩ := fields
  simp [parse, op, imm, signed, bits]
  clear op imm unpack
  split <;> omega

private theorem parse_lui {d : Nat} {x : Int} (hd : d < 32)
    (hx : -524288 ≤ x) (hy : x < 524288) : parse (lui d x) = .lui d x := by
  let w := lui d x
  have fields : w % 128 = 55 ∧ w / 128 % 32 = d ∧ w / 4096 = bits x 20 := by
    simp only [w, lui, Nat.or_assoc]
    simp (disch := omega) only [pack]
    omega
  change parse w = _
  obtain ⟨op, rd, imm⟩ := fields
  simp [parse, op, rd, imm, signed, bits]
  split <;> omega

private theorem parse_encode {i : RInstr} (h : Encodable i) : parse i.encode = i := by
  cases i with
  | ecall | sfence => rfl
  | j => exact parse_j h.1 h.2
  | beq => exact parse_b h.1 h.2.1 h.2.2.1 h.2.2.2
  | lui => exact parse_lui h.1 h.2.1 h.2.2
  | add d a b =>
    obtain ⟨op, rd, fn, ra, rb, hi⟩ := parse_r (g := 0) h.1 h.2.1 h.2.2
      (by decide : 0 < 8) (by decide : 51 < 128)
    simp [RInstr.encode, Backend.Rv64.add, parse, op, rd, fn, ra, rb, hi]
  | sub d a b =>
    obtain ⟨op, rd, fn, ra, rb, hi⟩ := parse_r (g := 32) h.1 h.2.1 h.2.2
      (by decide : 0 < 8) (by decide : 51 < 128)
    simp [RInstr.encode, Backend.Rv64.sub, parse, op, rd, fn, ra, rb, hi]
  | sltu d a b =>
    obtain ⟨op, rd, fn, ra, rb, hi⟩ := parse_r (g := 0) h.1 h.2.1 h.2.2
      (by decide : 3 < 8) (by decide : 51 < 128)
    simp [RInstr.encode, Backend.Rv64.sltu, parse, op, rd, fn, ra, rb]
  | and d a b =>
    obtain ⟨op, rd, fn, ra, rb, hi⟩ := parse_r (g := 0) h.1 h.2.1 h.2.2
      (by decide : 7 < 8) (by decide : 51 < 128)
    simp [RInstr.encode, Backend.Rv64.and, parse, op, rd, fn, ra, rb]
  | sd b a =>
    obtain ⟨op, rd, fn, ra, rb, hi⟩ := parse_r (g := 0) (by decide : 0 < 32) h.2 h.1
      (by decide : 3 < 8) (by decide : 35 < 128)
    change parse (rType 0 b a 3 0 35) = _
    simp [parse, op, ra, rb]
  | addi d a x =>
    obtain ⟨op, rd, fn, ra, imm⟩ := parse_i (x := x) h.1 h.2.1
      (by decide : 0 < 8) (by decide : 19 < 128)
    simp [RInstr.encode, addi, parse, op, rd, ra, fn, imm, signed, bits]
    simp only [Encodable] at h
    split <;> omega
  | addiw d a x =>
    obtain ⟨op, rd, fn, ra, imm⟩ := parse_i (x := x) h.1 h.2.1
      (by decide : 0 < 8) (by decide : 27 < 128)
    simp [RInstr.encode, addiw, parse, op, rd, ra, imm, signed, bits]
    simp only [Encodable] at h
    split <;> omega
  | slli d a x =>
    obtain ⟨op, rd, fn, ra, imm⟩ := parse_i (x := ↑x) h.1 h.2.1
      (by decide : 1 < 8) (by decide : 19 < 128)
    simp [RInstr.encode, slli, parse, op, rd, ra, fn, imm, bits]
    simp only [Encodable] at h
    omega
  | ld d a =>
    obtain ⟨op, rd, fn, ra, imm⟩ := parse_i (x := 0) h.1 h.2
      (by decide : 3 < 8) (by decide : 3 < 128)
    simp [RInstr.encode, ld, parse, op, rd, ra]

theorem decode_encode {i : RInstr} (h : Encodable i) : decode i.encode = some i := by
  simp [decode, parse_encode h]

/-- The upper endpoint produced by rounded LI materialization aliases the lower endpoint. -/
def canonical : RInstr → RInstr
  | .lui d x => if x = 524288 then .lui d (-524288) else .lui d x
  | i => i

theorem exec_canonical (i : RInstr) (t : RSt) : exec1 (canonical i) t = exec1 i t := by
  cases i <;> try rfl
  simp only [canonical]
  split <;> subst_vars <;> rfl

theorem next_canonical (i : RInstr) (pc : Int) (t : RSt) : next (canonical i) pc t = next i pc t := by
  cases i <;> try rfl
  simp only [canonical]
  split <;> rfl

private theorem li_registers {d : Nat} (hd : d < 32) (fuel : Nat) (x : Int) :
    ∀ i ∈ liS d fuel x, Encodable (canonical i) := by
  induction fuel generalizing x with
  | zero => simp [liS]
  | succ fuel ih =>
    rw [liS]
    split
    · rename_i hf; simp [fits] at hf; simp [canonical, Encodable, hd]; omega
    split
    · rename_i hf; simp [fits] at hf
      dsimp only; split <;> simp only [List.forall_mem_cons, canonical] <;> split <;> simp [Encodable, hd] <;> omega
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact ih _ i h
      · split at h <;> simp at h <;> rcases h with rfl | rfl <;> simp [canonical, Encodable, hd] <;> omega

private theorem basic_registers {b : Basic} {xs : List RInstr} (ok : lowerB b = .ok xs) :
    ∀ i ∈ xs, Encodable (canonical i) := by
  cases b with
  | li => obtain ⟨hr, _, rfl⟩ := lowerB_li ok; exact li_registers (by omega) _ _
  | add => obtain ⟨_, _, _, rfl⟩ := lowerB_add ok; simp [canonical, Encodable]; omega
  | sub => obtain ⟨_, _, _, rfl⟩ := lowerB_sub ok; simp [canonical, Encodable, TP]; omega
  | ld => obtain ⟨_, _, rfl⟩ := lowerB_ld ok; simp [canonical, Encodable, TP, GP]; omega
  | st => obtain ⟨_, _, rfl⟩ := lowerB_st ok; simp [canonical, Encodable, TP, GP]; omega
  | fence => cases ok; simp [canonical, Encodable]
  | ldw | stw => cases ok

private theorem instr_registers {C : List Instr} {k : Nat} {a : Instr} {xs : List RInstr}
    (ok : lowerI C k a = .ok xs) : ∀ i ∈ xs, Encodable (canonical i) := by
  cases a with
  | basic b => exact basic_registers (b := b) ok
  | bz =>
    obtain ⟨_, o, ht, rfl⟩ := lowerI_bz ok;
    have hf : fits (4*o) 13 := by
      apply Classical.byContradiction; intro h
      simp at h
      simp [lowerI,lowerUsing,ht,bind,Except.bind,h,throw,throwThe,MonadExceptOf.throw] at ok
    simp [fits] at hf; simp [canonical, Encodable]; omega
  | jmp =>
    obtain ⟨o, ht, rfl⟩ := lowerI_jmp ok
    have hf : fits (4*o) 21 := by
      apply Classical.byContradiction; intro h
      simp at h
      simp [lowerI,lowerUsing,ht,bind,Except.bind,h,throw,throwThe,MonadExceptOf.throw] at ok
    simp [fits] at hf; simp [canonical, Encodable]; omega

private theorem from_registers {C code : List Instr} {k : Nat} {xs : List RInstr}
    (ok : lowerFrom C k code = .ok xs) : ∀ i ∈ xs, Encodable (canonical i) := by
  induction code generalizing k xs with
  | nil => cases ok; simp [canonical, Encodable]
  | cons a rest ih =>
    simp only [lowerFrom, bind, Except.bind] at ok
    split at ok; · cases ok
    rename_i chunk hchunk
    split at ok; · cases ok
    rename_i tail htail
    simp [pure, Except.pure] at ok; subst xs
    intro i hi
    exact (List.mem_append.mp hi).elim (instr_registers hchunk i) (ih htail i)

theorem lowerA_decode {C : List Instr} {xs : List RInstr} (ok : lowerA C = .ok xs) :
    ∀ i ∈ xs, decode i.encode = some (canonical i) := by
  intro i hi
  have eq : (canonical i).encode = i.encode := by
    cases i <;> try rfl
    simp only [canonical]
    split <;> subst_vars <;> rfl
  rw [← eq]
  exact decode_encode (from_registers (C := C) (code := C) (k := 0) ok i hi)

end FormLang.Stage2.NativeDecode
