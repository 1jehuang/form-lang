import FormLang.Simd.Relocation

/-!
# Decoding the in-place vector patches

The input to `decode` is one unsigned instruction word, *not* a plan tag.
We reuse `NativeDecode` for the scalar backend subset and `Rvv.decode`
for unmasked vv operations. The other formats here follow RV64I, Zicsr
and the RISC-V V 1.0 OP-V and unit-stride load/store tables. Only the
forms used here are needed, in particular short positive aligned B offsets
and `vsetivli` with AVL 4 and vtype `ta,ma,e64,m2`. PCs and decoded branch
displacements count 32-bit instructions, as in `Backend.Rv64.next`.
-/
namespace FormLang.Simd.VectorPatch
open Relocation Backend.Rv64 Stage2

inductive Op where
  | rv (ins : RInstr)
  | bltu (a b delta : Nat)
  | bgeu (a b delta : Nat)
  | csrsStatus (rs : Nat)
  | ebreak
  | vset4 (rd : Nat)
  | mvvi (d : Reg) (imm : Int)
  | mvvv (d a : Reg)
  | mvvx (d : Reg) (rs : Nat)
  | xorvi (d a : Reg) (imm : Int)
  | vv (op : Bin) (d a b : Reg)
  | unit64 (store : Bool) (v : Reg) (rs : Nat)
  deriving DecidableEq, Repr

private def group (v : Nat) : Option Reg :=
  if h : v % 2 = 0 ∧ v / 2 < 16 then some ⟨v / 2, h.2⟩ else none

private theorem group_even (r : Reg) : group (2 * r.val) = some r := by
  simp [group, r.isLt]

private def signed5 (x : Nat) : Int := if x < 16 then x else (x : Int) - 32

/-- `g` is bits 31:25, including vm. For vmv, vs2 must be zero. For
vxor.vi, vs2 is the source and the immediate is sign-extended. -/
private def extraV (d f a b g : Nat) : Option Op := do
  if f = 7 ∧ g = 0x66 ∧ b = 0x19 ∧ a = 4 then return .vset4 d
  let vd ← group d
  if g = 0x17 ∧ f = 3 then return .xorvi vd (← group b) (signed5 a)
  if g ≠ 0x2f ∨ b ≠ 0 then none
  else if f = 0 then return .mvvv vd (← group a)
  else if f = 3 then return .mvvi vd (signed5 a)
  else if f = 4 then return .mvvx vd a
  else none

/-- In a short B displacement, bits 31:25 and 8:7 are zero. Bits 11:9
then give the displacement in words. For unit64 we check nf, mew, mop,
vm, lumop/sumop and width, not just the opcode. -/
def decode (w : Nat) : Option Op :=
  let opc := w % 128
  let d := w / 128 % 32
  let f := w / 4096 % 8
  let a := w / 32768 % 32
  let b := w / 1048576 % 32
  let g := w / 33554432
  if w < 2^32 then
    if opc = 0x57 then
      match Rvv.decode w with
      | some (.bin op vd a b) => some (.vv op vd a b)
      | _ => extraV d f a b g
    else if opc = 7 ∨ opc = 0x27 then
      if g = 1 ∧ b = 0 ∧ f = 7 then (group d).map fun v => .unit64 (opc == 0x27) v a
      else none
    else if opc = 0x63 ∧ 6 ≤ f then
      if g = 0 ∧ d % 4 = 0 ∧ 0 < d then
        some (if f = 6 then .bltu a b (d / 4) else .bgeu a b (d / 4))
      else none
    else if opc = 0x73 ∧ w / 1048576 = 0x100 ∧ f = 2 ∧ d = 0 then some (.csrsStatus a)
    else if w = 0x00100073 then some .ebreak
    else (NativeDecode.decode w).map Op.rv
  else none

/-- No restriction beyond the real scalar register bank, including its
last member. This includes internal scalar temporaries of the frontend. -/
def home (a : Fin 27) : Nat := 5 + a.val

def setup : List Op :=
  [.rv (.addi 4 0 512), .csrsStatus 4, .vset4 4, .rv (.addi 4 4 (-4)),
   .rv (.beq 4 0 2), .ebreak, .rv (.lui 1 4096), .rv (.addi 1 1 (-3)),
   .rv (.lui 2 1), .rv (.addi 2 2 (-3))]

def clear (n : Nat) : List Op :=
  (List.range n).map fun i => .mvvi (Fin.ofNat 16 i) 0

def guard (a : Fin 27) : List Op :=
  [.bgeu (home a) 1 4, .bltu (home a) 2 4, .rv (.addi 4 (home a) (-515)),
   .bgeu 4 2 2, .ebreak]

def transfer (store : Bool) (v : Reg) (a : Fin 27) : List Op :=
  guard a ++ [.rv (.slli 4 (home a) 3), .rv (.add 4 4 3), .unit64 store v 4]

def expansion : Plan → List Op
  | .init n => setup ++ clear n
  | .mov d a => [.mvvv d a]
  | .complement d a => [.xorvi d a (-1)]
  | .splat d a => [.mvvx d (home a)]
  | .load d a => transfer false d a
  | .store d a => transfer true d a
  | .bin op d a b => [.vv op d a b]

private theorem field {w scale n digit high : Nat}
    (h : w / scale = digit + n * high) (hd : digit < n) :
    w / scale % n = digit ∧ w / (scale * n) = high := by
  rw [← Nat.div_div_eq_div_mul, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private theorem fields {w opc d f a b g : Nat}
    (pack : w = opc + 128*d + 4096*f + 32768*a + 1048576*b + 33554432*g)
    (hop : opc < 128) (hd : d < 32) (hf : f < 8) (ha : a < 32) (hb : b < 32) (hg : g < 128) :
    w < 2^32 ∧ w % 128 = opc ∧ w / 128 % 32 = d ∧ w / 4096 % 8 = f ∧
    w / 32768 % 32 = a ∧ w / 1048576 % 32 = b ∧ w / 33554432 = g := by
  have ww : w < 2^32 := by omega
  have bits : w / 1 = opc + 128 * (d + 32 * (f + 8 * (a + 32 * (b + 32 * g)))) := by
    rw [Nat.div_one]; omega
  obtain ⟨op, w7⟩ := field bits hop
  obtain ⟨rd, w12⟩ := field w7 hd
  obtain ⟨fn, w15⟩ := field w12 hf
  obtain ⟨ra, w20⟩ := field w15 ha
  obtain ⟨rb, w25⟩ := field w20 hb
  rw [Nat.div_one] at op
  exact ⟨ww, op, rd, fn, ra, rb, w25⟩

private theorem extra {w d f a b g : Nat}
    (pack : w = 0x57 + 128*d + 4096*f + 32768*a + 1048576*b + 33554432*g)
    (hd : d < 32) (hf : f < 8) (ha : a < 32) (hb : b < 32) (hg : g < 128)
    (other : Rvv.opOf (g / 2) f = none) : decode w = extraV d f a b g := by
  obtain ⟨ww, opc, vd, f3, ra, rb, hi⟩ := fields pack (by decide) hd hf ha hb hg
  have f6 : w / 67108864 = g / 2 := by rw [← hi, Nat.div_div_eq_div_mul]
  have noBin : Rvv.decode w = none := by
    unfold Rvv.decode
    rw [f6, f3, other]
    split <;> rfl
  simp only [decode, ww, opc, ite_true, noBin, f3, vd, ra, rb, hi]

private theorem decode_zero (d : Reg) :
    decode (1577070679 + 256 * d.val) = some (.mvvi d 0) := by
  rw [extra (d := 2*d.val) (f := 3) (a := 0) (b := 0) (g := 0x2f)
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl]
  simp [extraV, group_even, signed5]

private theorem decode_mov (d a : Reg) :
    decode (1577058391 + 256 * d.val + 65536 * a.val) = some (.mvvv d a) := by
  rw [extra (d := 2*d.val) (f := 0) (a := 2*a.val) (b := 0) (g := 0x2f)
    (by omega) (by omega) (by decide) (by omega) (by decide) (by decide) rfl]
  simp [extraV, group_even]

private theorem decode_complement (d a : Reg) :
    decode (772780119 + 256 * d.val + 2097152 * a.val) = some (.xorvi d a (-1)) := by
  rw [extra (d := 2*d.val) (f := 3) (a := 31) (b := 2*a.val) (g := 0x17)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) rfl]
  simp [extraV, group_even, signed5]

private theorem decode_splat (d : Reg) (a : Fin 27) :
    decode (1577074775 + 256*d.val + (163840 + 32768*a.val)) = some (.mvvx d (home a)) := by
  rw [extra (d := 2*d.val) (f := 4) (a := home a) (b := 0) (g := 0x2f)
    (by unfold home; omega) (by omega) (by decide) (by unfold home; omega)
    (by decide) (by decide) rfl]
  simp [extraV, group_even]

private theorem decode_vv (op : Bin) (d a b : Reg) :
    decode (Rvv.rvword op d a b) = some (.vv op d a b) := by
  obtain ⟨ww, opc, _⟩ := Rvv.rvword_fields op d a b
  simp only [decode, ww, opc, ite_true, Rvv.roundtrip]

private theorem decode_unit (store : Bool) (d : Reg) :
    decode ((if store then 33714215 else 33714183) + 256*d.val) = some (.unit64 store d 4) := by
  let w := (if store then 33714215 else 33714183) + 256*d.val
  obtain ⟨ww, opc, vd, f, a, b, g⟩ := fields (w := w) (opc := if store then 0x27 else 7)
    (d := 2*d.val) (f := 7) (a := 4) (b := 0) (g := 1) (by unfold w; split <;> omega)
    (by split <;> decide) (by omega) (by decide) (by decide) (by decide) (by decide)
  change decode w = _
  cases store <;> simp [decode, ww, opc, vd, f, a, b, g, group_even]

private theorem decode_unsigned (a : Fin 27) (ge : Bool) :
    decode ((if ge then 1079395 else 2123875) + (163840 + 32768*a.val)) =
      some (if ge then .bgeu (home a) 1 4 else .bltu (home a) 2 4) := by
  let w := (if ge then 1079395 else 2123875) + (163840 + 32768*a.val)
  obtain ⟨ww, opc, d, f, ra, b, g⟩ := fields (w := w) (opc := 99) (d := 16)
    (f := if ge then 7 else 6) (a := home a) (b := if ge then 1 else 2) (g := 0)
    (by unfold w home; split <;> omega) (by decide) (by decide) (by split <;> decide)
    (by unfold home; omega) (by split <;> decide) (by decide)
  change decode w = _
  cases ge <;> simp [decode, ww, opc, d, f, ra, b, g]

private theorem pack {x y n : Nat} (h : y < 2^n) :
    x <<< n ||| y = x * 2^n + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

private theorem decode_i {w : Nat} {ins : RInstr} (eq : w = ins.encode)
    (b : w < 2^32) (opc : w % 128 = 19) (ok : NativeDecode.Encodable ins) :
    decode w = some (.rv ins) := by
  have ne : w ≠ 0x100073 := by omega
  simp [decode, b, opc, ne, show NativeDecode.decode w = some ins from
    eq.symm ▸ NativeDecode.decode_encode ok]

private theorem decode_sub (a : Fin 27) :
    decode (3754951187 + (163840 + 32768*a.val)) = some (.rv (.addi 4 (home a) (-515))) := by
  apply decode_i _ (by omega) (by omega) (by simp only [NativeDecode.Encodable, home]; omega)
  simp only [RInstr.encode, addi, iType, Nat.or_assoc, home]
  simp (disch := omega) only [pack]
  change _ = 3581 * 1048576 + _
  omega

private theorem decode_shift (a : Fin 27) :
    decode (3150355 + (163840 + 32768*a.val)) = some (.rv (.slli 4 (home a) 3)) := by
  apply decode_i _ (by omega) (by omega) (by simp only [NativeDecode.Encodable, home]; omega)
  simp only [RInstr.encode, slli, iType, Nat.or_assoc, home]
  simp (disch := omega) only [pack]
  change _ = 3 * 1048576 + _
  omega

private theorem cons {w : Nat} {ws : List Nat} {i : Op} {is : List Op}
    (head : decode w = some i) (tail : ws.map decode = is.map some) :
    (w :: ws).map decode = (i :: is).map some := by rw [List.map_cons, List.map_cons, head, tail]

private theorem decode_transfer (store : Bool) (v : Reg) (a : Fin 27) :
    (Plan.patch (if store then .store v a else .load v a)).map decode =
      (transfer store v a).map some := by
  have ge := decode_unsigned a true
  have lt := decode_unsigned a false
  have last := decode_unit store v
  cases store <;> exact cons ge (cons lt (cons (decode_sub a) (cons rfl (cons rfl
    (cons (decode_shift a) (cons rfl (cons last rfl)))))))

private theorem decode_init {n : Nat} (bound : n ≤ 16) :
    (Plan.init n).patch.map decode = (setup ++ clear n).map some := by
  rw [Plan.patch, List.map_append, List.map_append]
  congr 1
  rw [clear, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  have lt : i < 16 := Nat.lt_of_lt_of_le (List.mem_range.mp hi) bound
  simpa [Fin.ofNat, Nat.mod_eq_of_lt lt] using (decode_zero ⟨i, lt⟩)

/-- Every word decodes, including skipped words. The only extra condition
is the finite number of m2 groups in the setup sequence. -/
theorem decode_patch (v : Plan) (groups : ∀ n, v = .init n → n ≤ 16) :
    v.patch.map decode = (expansion v).map some := by
  cases v with
  | init n => exact decode_init (groups n rfl)
  | load d a => exact decode_transfer false d a
  | store d a => exact decode_transfer true d a
  | mov d a => exact congrArg (· :: []) (decode_mov d a)
  | complement d a => exact congrArg (· :: []) (decode_complement d a)
  | splat d a => exact congrArg (· :: []) (decode_splat d a)
  | bin op d a b => exact congrArg (· :: []) (decode_vv op d a b)

/-- Cut the actual patched stream at consecutive relocation boundaries. -/
theorem patched_window {p : List Row} {raw : List Nat} {i : Nat} {v : Plan}
    (payload : ScalarPayload p raw) (src : p[i]? = some (.vector v)) :
    ((patched p raw).drop (offset p i)).take (offset p (i+1) - offset p i) = v.patch := by
  rw [offset_succ src, Nat.add_sub_cancel_left, Row.words, Plan.patch_length]
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hk; exact (payload.vector src hk).2
  · rw [List.getElem?_eq_none (by rw [Plan.patch_length]; omega)]

end FormLang.Simd.VectorPatch
