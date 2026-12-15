import FormLang.Hardware.LogicBlock

/-! A whole SysV AMD64 leaf, admitted before entry: AVX2 Boolean register
operations, one VMOVDQU [rdi],ymmN at any instruction boundary, more register
operations and an exact near RET. This is a language of byte strings, not a
search for a byte pattern. Unsupported input is not executed. Intel SDM
325383-086US vol. 2: MOVDQU (VEX.256.F3.0F.WIG 7F /r), RET (C3).
We admit the canonical two-byte VEX store only, including high sources. -/
namespace FormLang.Hardware.Avx2Leaf
open RegisterFile Avx2Logic LogicBlock

structure Code where
  pre : List Op
  src : Reg
  post : List Op
  deriving DecidableEq, Repr

/-- Inverted R extends the source register. Mod=00, r/m=111 is [RDI]. -/
def storeBytes (r : Reg) : Bytes :=
  [0xc5, if r.val < 8 then 0xfe else 0x7e, 0x7f, UInt8.ofNat (8 * (r.val % 8) + 7)]

def storeReg (bs : Bytes) : Option Reg :=
  (List.finRange 16).find? fun r => bs == storeBytes r

theorem store_exact (bs : Bytes) (r : Reg) : storeReg bs = some r ↔ bs = storeBytes r := by
  constructor
  · intro h
    unfold storeReg at h
    have test := List.find?_some h
    exact eq_of_beq test
  · rintro rfl
    exact (by decide +kernel : ∀ i, storeReg (storeBytes i) = some i) r

def assembleLeaf (c : Code) : Bytes :=
  assemble c.pre ++ storeBytes c.src ++ assemble c.post ++ [0xc3]

private def part (ins tail : Bytes) (rest : Option Code) : Option Code :=
  match storeReg ins with
  | some r => (parse tail).map fun ops => ⟨[], r, ops⟩
  | none => do
    let op ← Avx2Logic.decode ins
    let c ← rest
    return {c with pre := op :: c.pre}

/-- Walk instruction boundaries until the store. The suffix must be an
entire logic block. A second store, a truncated prefix or an early RET fails. -/
private def scan : Bytes → Option Code
  | a :: b :: c :: d :: rest =>
    if a == 0xc4 then
      match rest with
      | [] => none
      | e :: tail => part [a,b,c,d,e] tail (scan tail)
    else part [a,b,c,d] rest (scan rest)
  | [] | [_] | [_,_] | [_,_,_] => none

def decode (bs : Bytes) : Option Code :=
  match bs.reverse with
  | 0xc3 :: tail => scan tail.reverse
  | _ => none

def Code.logic (c : Code) := c.pre.length + c.post.length

private theorem part_bound (ins tail : Bytes) (width : 4 ≤ ins.length) (c : Code)
    (rest : Option Code) (ih : ∀ k, rest = some k → 4 * (k.logic + 1) ≤ tail.length)
    (ok : part ins tail rest = some c) : 4 * (c.logic + 1) ≤ tail.length + ins.length := by
  unfold part at ok
  split at ok
  · obtain ⟨ops,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    have := length_floor _ _ h
    simp only [Code.logic, List.length_nil]; omega
  · cases h : Avx2Logic.decode ins <;> cases hr : rest <;> simp [h,hr] at ok
    subst c
    have := ih _ hr
    simp only [Code.logic, List.length_cons] at *; omega

private theorem scan_bound (bs : Bytes) (c : Code) (ok : scan bs = some c) :
    4 * (c.logic + 1) ≤ bs.length := by
  induction bs using scan.induct generalizing c with
  | case1 => simp_all [scan]
  | case2 a b d e h f tail ih =>
    rw [scan, ite_eq_left h] at ok
    exact part_bound [a,b,d,e,f] tail (by simp) c _ ih ok
  | case3 a b d e tail h ih =>
    rw [scan.eq_def] at ok
    simp only [h] at ok
    exact part_bound [a,b,d,e] tail (by simp) c _ ih ok
  | case4 => simp_all [scan]
  | case5 => simp_all [scan]
  | case6 => simp_all [scan]
  | case7 => simp_all [scan]

/-- At least four bytes per vector instruction and one more for RET. -/
theorem length_floor (bs : Bytes) (c : Code) (ok : decode bs = some c) :
    4 * (c.logic + 1) + 1 ≤ bs.length := by
  unfold decode at ok
  split at ok
  · rename_i tail h
    have n := congrArg List.length h
    have bound := scan_bound _ _ ok
    simp only [List.length_reverse, List.length_cons] at n bound
    omega
  · contradiction

private theorem prepend (o : Op) (tail : Bytes) (c : Code) (h : scan tail = some c) :
    scan (encode o ++ tail) = some {c with pre := o :: c.pre} := by
  have decoded := Avx2Logic.roundtrip o
  have disjoint : storeReg (encode o) = none := by
    cases h : storeReg (encode o) with
    | none => rfl
    | some r =>
      rw [(store_exact _ _).mp h] at decoded
      have : ∀ i, Avx2Logic.decode (storeBytes i) = none := by decide +kernel
      rw [this] at decoded; contradiction
  have step : scan (encode o ++ tail) = part (encode o) tail (scan tail) := by
    unfold encode
    split <;> simp only [encode3, List.cons_append, List.nil_append] <;> rw [scan.eq_def] <;> rfl
  rw [step]; simp [part,disjoint,decoded,h]

theorem roundtrip (c : Code) : decode (assembleLeaf c) = some c := by
  rcases c with ⟨pre,r,post⟩
  unfold assembleLeaf decode
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  change scan (assemble pre ++ storeBytes r ++ assemble post).reverse.reverse = _
  rw [List.reverse_reverse, List.append_assoc]
  induction pre with
  | nil =>
    change scan (storeBytes r ++ assemble post) = _
    have he : scan (storeBytes r ++ assemble post) =
        part (storeBytes r) (assemble post) (scan (assemble post)) := by
      rw [scan.eq_def]; rfl
    rw [he]
    simp [part, (store_exact _ r).mpr rfl, roundtrip_block]
  | cons o ops ih =>
    simp only [assemble, List.flatMap_cons, List.append_assoc]
    exact prepend o _ _ ih

example : decode (storeBytes 0 ++ storeBytes 1 ++ [0xc3]) = none := by decide
example : decode (storeBytes 1 ++ [0xc3,0xc3]) = none := by decide
example : decode [0xc5,0xfe,0x7f,0x1e,0xc3] = none := by decide -- [RSI], not [RDI]

end FormLang.Hardware.Avx2Leaf
