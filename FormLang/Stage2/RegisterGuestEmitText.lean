import FormLang.Stage2.RegisterGuestWire

/-!
# Unsigned decimal and four-field output

`block k v` is the high-to-low sequence emitted from the power at 5100+k,
including any internal zeros. Removing its last digit proves agreement
with Lean's low-to-high division recurrence without enumerating u64 words.
-/
namespace FormLang.Stage2.RegisterGuest.Emit
open Isa

def digits (v : Nat) := (Nat.toDigits 10 v).map Char.toNat

def block : Nat → Nat → List Nat
  | 0, v => [48 + v]
  | k+1, v => (48 + v / 10^(k+1)) :: block k (v % 10^(k+1))

private theorem block_snoc (k v : Nat) : block (k+1) v = block k (v/10) ++ [48 + v%10] := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [block,ih,block.eq_2 (v/10) k,Nat.pow_succ 10 (k+1),Nat.mod_mul_left_div_self,
      Nat.mod_mul_left_mod,Nat.div_div_eq_div_mul,Nat.mul_comm 10 (10^(k+1))]; rfl

theorem block_eq {k v : Nat} (leading : k = 0 ∨ 10^k ≤ v) (limit : v < 10^(k+1)) :
    block k v = digits v := by
  induction k generalizing v with
  | zero =>
    change v < 10 at limit
    rw [digits,Nat.toDigits_of_lt_base limit,List.map_singleton,
      Nat.toNat_digitChar_of_lt_ten limit]; rfl
  | succ k ih =>
    have pos : 0 < 10^k := Nat.pow_pos (by decide)
    have low := leading.resolve_left (Nat.succ_ne_zero _)
    rw [Nat.pow_succ] at low limit
    rw [block_snoc,ih (.inr (by omega)) (by omega),digits,digits,
      Nat.toDigits_of_base_le (by decide) (show 10 ≤ v by omega),List.map_append,
      List.map_singleton,Nat.toNat_digitChar_of_lt_ten (by omega)]

def fields : List Nat → List Nat
  | [] => []
  | v :: vs => 32 :: (digits v ++ fields vs)

def row (i : Instr) : List Nat :=
  match encode i with
  | [op,a,b,c] => 10 :: (digits op ++ 32 :: (digits a ++ 32 :: (digits b ++ 32 :: digits c)))
  | _ => []

theorem row_eq {i : Instr} {op a b c : Nat} (h : encode i = [op,a,b,c]) :
    row i = (10 :: digits op) ++ fields [a,b,c] := by
  simp only [row,h,fields,List.cons_append,List.append_nil]

def header (n : Nat) : List Nat := 65 :: 32 :: digits n

theorem sysA_eq (code : List Instr) :
    NamedScalar.sysA code = header code.length ++ code.flatMap row := rfl

end FormLang.Stage2.RegisterGuest.Emit
