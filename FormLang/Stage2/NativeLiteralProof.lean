import FormLang.Stage2.NativeLiteral

/-! Arithmetic correspondence of the register algorithm in `NativeLiteral.emit`
with the production backend. This is not a theorem about Sys execution. -/
namespace FormLang.Stage2.NativeLiteral
open Backend.Rv64

/-- r13 and r14 after `k` iterations of long division. -/
private def scan (x : Nat) : Nat → Nat × Nat
  | 0 => (0,x)
  | k+1 =>
    let (q,r) := scan x k
    if 2^62 ≤ r then (2*q+1,2*(r-2^62)) else (2*q,2*r)

private theorem scan_inv (x : Nat) (hx : x < 2^63) (k : Nat) :
    let (q,r) := scan x k
    2^63*q + r = x * 2^k ∧ r < 2^63 := by
  induction k with
  | zero => simp [scan,hx]
  | succ k ih =>
    rw [Nat.pow_succ _ k, ← Nat.mul_assoc]
    simp only [scan] at *
    split <;> simp only <;> omega

attribute [irreducible] scan

private theorem scan_div (x : Nat) (hx : x < 2^63) :
    (scan x 51).1 = x/4096 := by
  have h := scan_inv x hx 51
  dsimp only at h
  omega

private def rounded (x : Nat) :=
  let q := (scan x 51).1
  if x - q*4096 < 2048 then q else q+1

private theorem rounded_eq (x : Nat) (hx : x < 2^63) :
    rounded x = (x+2048)/4096 := by
  unfold rounded
  rw [scan_div x hx]
  dsimp only
  split <;> omega

private def view (neg : Bool) (x : Nat) : Int := if neg then -(x:Int)-1 else x
private def low (neg : Bool) (x : Nat) := if neg then 4095-x%4096 else x%4096
private def top (neg : Bool) (x : Nat) := if neg then 2^20-rounded x else rounded x
private def next (neg : Bool) (x : Nat) := if neg then rounded x-1 else rounded x

private def addLow (d op lo : Nat) :=
  if lo = 0 then [] else [op + d*128 + d*32768 + lo*1048576]

/-- Runtime field arithmetic, with one level per pending digit plus the base. -/
def expand (d : Nat) (neg : Bool) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x =>
    if x < 2048 then [0x13 + d*128 + low neg x*1048576]
    else if x < 2^31 then
      (0x37 + d*128 + top neg x*4096) :: addLow d 0x1b (low neg x)
    else expand d neg k (next neg x) ++
      (0xc01013 + d*128 + d*32768) :: addLow d 0x13 (low neg x)

private theorem encI (v : Int) (r f d op : Nat) (hr : r < 32) (hf : f < 8)
    (hd : d < 32) (ho : op < 128) :
    iType v r f d op = op + d*128 + r*32768 + f*4096 + bits v 12*1048576 := by
  have h : bits v 12 < 4096 := by unfold bits; omega
  have e : iType v r f d op = iType (bits v 12) r f d op := by
    have he : bits (bits v 12) 12 = bits v 12 := by
      unfold bits; omega
    unfold iType
    rw [he]
  rw [e, NativeFormat.iType_arith _ _ _ _ _ h hr hf hd ho]
  omega

private theorem encU (v : Int) (d : Nat) (hd : d < 32) :
    lui d v = 0x37 + d*128 + bits v 20*4096 := by
  unfold lui
  rw [Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt (show 0x37 < 2^7 by decide), Nat.shiftLeft_eq d]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show d*2^7+0x37 < 2^12 by omega), Nat.shiftLeft_eq]
  omega

private theorem encLow (v : Int) (d : Nat) (hd : d < 32) (hv : -2048 ≤ v ∧ v < 2048)
    (op : Nat) (ho : op < 128) :
    (if v = 0 then [] else [iType v d 0 d op]) = addLow d op (bits v 12) := by
  have e : bits v 12 = 0 ↔ v = 0 := by unfold bits; omega
  have h := encI v d 0 d op hd (by decide) hd ho
  rw [Nat.zero_mul, Nat.add_zero] at h
  unfold addLow
  simp only [h,e]

private theorem fits_eq (neg : Bool) (x : Nat) (w : Nat) (hw : w = 12 ∨ w = 32) :
    fits (view neg x) w = true ↔ x < 2^(w-1) := by
  rcases hw with rfl | rfl <;> cases neg <;> simp [fits,view] <;> omega

private theorem encBase (d : Nat) (hd : d < 32) (neg : Bool) (x : Nat)
    (hx : 2048 ≤ x) (h : x < 2^31) :
    let v := view neg x
    let hi := (v+2048)/4096
    let lo := v-hi*4096
    (RInstr.lui d hi :: (if lo = 0 then [] else [.addiw d d lo])).map RInstr.encode =
      (0x37 + d*128 + top neg x*4096) :: addLow d 0x1b (low neg x) := by
  intro v hi lo
  have hhi : bits hi 20 = top neg x := by
    unfold hi v top view bits
    rw [rounded_eq x (by omega)]
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hlo : bits lo 12 = low neg x := by
    unfold lo hi v low view bits
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hb : -2048 ≤ lo ∧ lo < 2048 := by unfold lo hi; omega
  simp only [List.map_cons,List.map_nil,apply_ite (List.map RInstr.encode),RInstr.encode,addiw]
  rw [encU _ _ hd,hhi,encLow _ _ hd hb _ (by decide),hlo]

private def bound : Nat → Nat
  | 0 => 2^31
  | k+1 => bound k * 4096 - 2048

private theorem expand_aux (d : Nat) (hd : d < 32) (neg : Bool) :
    ∀ k fuel x, k < fuel → x < bound k → x < 2^63 →
      (liS d fuel (view neg x)).map RInstr.encode = expand d neg (k+1) x
  | k, fuel+1, x, hf, hk, hx => by
    rw [liS,expand]
    simp only [fits_eq neg x 12 (Or.inl rfl),fits_eq neg x 32 (Or.inr rfl)]
    by_cases hs : x < 2048
    · rw [ite_eq_left hs,ite_eq_left hs]
      have he : bits (view neg x) 12 = low neg x := by
        cases neg <;> simp [bits,view,low] <;> omega
      simp only [List.map_cons,List.map_nil,RInstr.encode,addi]
      rw [encI _ _ _ _ _ (by decide) (by decide) hd (by decide),he]
      simp
    rw [ite_eq_right hs,ite_eq_right hs]
    by_cases hm : x < 2^31
    · rw [ite_eq_left hm,ite_eq_left hm]
      exact encBase d hd neg x (by omega) hm
    rw [ite_eq_right hm,ite_eq_right hm]
    cases k with
    | zero => exact False.elim (hm hk)
    | succ k =>
      let v := view neg x
      let lo := ((v % 4096) + 2048) % 4096 - 2048
      have boundNext : next neg x < bound k ∧ next neg x < 2^63 := by
        change x < bound k * 4096 - 2048 at hk
        unfold next
        rw [rounded_eq x hx]
        split <;> omega
      have he : (v-lo)/4096 = view neg (next neg x) := by
        unfold lo v view next
        rw [rounded_eq x hx]
        cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hlo : bits lo 12 = low neg x := by
        unfold lo v low view bits
        cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hb : -2048 ≤ lo ∧ lo < 2048 := by unfold lo; omega
      rw [he,List.map_append,expand_aux d hd neg k fuel _ (by omega) boundNext.1 boundNext.2]
      simp only [List.map_cons,List.map_nil,apply_ite (List.map RInstr.encode),RInstr.encode,addi,slli]
      rw [encLow _ _ hd hb _ (by decide),hlo,encI _ _ _ _ _ hd (by decide) hd (by decide)]
      rw [show bits (12:Nat) 12 = 12 from rfl]
      congr 2 <;> omega

/-- Three pending digits suffice. The unsigned algorithm agrees exactly with
production `li`, including order and suppression of zero low additions. -/
theorem expand_eq (rd n : Nat) (hd : rd ≤ 26) (hn : n < 2^64) :
    expand (5+rd) (decide (2^63 ≤ n)) 4 (if n < 2^63 then n else 2^64-1-n) =
      li (5+rd) n := by
  have hb : 2^63 ≤ bound 3 := by decide
  rw [← expand_aux _ (by omega) _ _ 12 _ (by decide) (by split <;> omega) (by split <;> omega)]
  unfold li
  have e : view (decide (2^63 ≤ n)) (if n < 2^63 then n else 2^64-1-n) = toS64 n := by
    unfold view toS64
    simp only [decide_eq_true_eq]
    split <;> split <;> omega
  rw [e]

end FormLang.Stage2.NativeLiteral
