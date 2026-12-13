import FormLang.Backend.X64Bitset

/-! Bit Hamming distance for equal-length byte strings. Only the XOR bits go
into the request. The independent specification counts unequal positions. -/
namespace FormLang.Sys.KDistance
open KService KInvoke Backend.X64

structure Job where
  left : List UInt8
  right : List UInt8
  same : left.length = right.length
  bound : left.length ≤ 31

def check (xs ys : List UInt8) : Option Job :=
  if h : xs.length = ys.length ∧ xs.length ≤ 31 then some ⟨xs, ys, h.1, h.2⟩ else none

/-- In byte order, least significant bit first within each byte. -/
def bits (j : Job) : List Bool :=
  (j.left.zip j.right).flatMap fun (x,y) =>
    (List.range 8).map (x ^^^ y).toNat.testBit

def request (owner epoch : Nat) (j : Job) : Request :=
  KBitset.request owner epoch (bits j)

/-- Sum the cardinalities of the mismatch sets, without using XOR or opcodes. -/
def distance (j : Job) : Nat :=
  ((j.left.zip j.right).map fun (x,y) =>
    ((List.range 8).filter fun i => x.toNat.testBit i != y.toNat.testBit i).length).sum

theorem mismatches (j : Job) : (bits j).count true = distance j := by
  rw [bits, List.count_flatMap, distance]
  congr 1
  apply List.map_congr_left
  rintro ⟨x,y⟩ _
  simp only [Function.comp_apply, UInt8.toNat_xor]
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 2
  funext i
  simp only [Function.comp_apply, Nat.testBit_xor]
  cases x.toNat.testBit i <;> cases y.toNat.testBit i <;> rfl

theorem cost (j : Job) : (bits j).length = 8 * j.left.length := by
  simp [bits, List.length_flatMap, List.map_const', List.sum_replicate_nat, ← j.same, Nat.mul_comm]

private theorem fits (j : Job) : (bits j).length < 256 := by
  rw [cost]
  have := j.bound
  omega

theorem no_wrap (j : Job) : (UInt8.ofNat (distance j)).toNat = distance j := by
  have h : distance j < 256 := by
    rw [← mismatches]
    exact Nat.lt_of_le_of_lt List.count_le_length (fits j)
  exact UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt h)

theorem exact_distance (j : Job) :
    engine 0 (KBitset.encode (bits j)) = some (UInt8.ofNat (distance j)) := by
  rw [KBitset.exact_count _ (fits j), mismatches]

theorem charged (j : Job) (owner : Nat) (a : Account)
    (fresh : a.epoch < 2^64-1) (fuel : 8 * j.left.length ≤ a.fuel) :
    dispatch engine a (request owner a.epoch j) =
      (.result (UInt8.ofNat (distance j)), ⟨a.epoch+1, a.fuel - 8 * j.left.length⟩) := by
  have len : (KBitset.encode (bits j)).length = 8 * j.left.length := by
    simp [KBitset.encode, cost]
  have small : 8 * j.left.length ≤ 256 := by have := j.bound; omega
  simp [dispatch, request, KBitset.request, len, Nat.not_le.mpr fresh,
    Nat.not_lt.mpr small, Nat.not_lt.mpr fuel, exact_distance]

open Guest.Low PairedService

theorem returned {j : Job} {b t i k x y n}
    (h : Input b t (request i k j)) (e : Entry b t (request i k j) x)
    (r : XSteps guestProgram 0 x stop y n) :
    reply y = .result (UInt8.ofNat (distance j)) ∧ y.m.mem = x.m.mem ∧
    n ≤ 95 * (8 * j.left.length) + 60 := by
  simpa only [mismatches, cost] using count h (fits j) e r

theorem isolated {j : Job} {b t i k x y n b' t' i' k' x' y' n'}
    (a : Input b t (request i k j)) (a' : Input b' t' (request i' k' j))
    (e : Entry b t (request i k j) x) (e' : Entry b' t' (request i' k' j) x')
    (r : XSteps guestProgram 0 x stop y n) (r' : XSteps guestProgram 0 x' stop y' n') :
    reply y = reply y' ∧ y.m.mem = x.m.mem ∧ y'.m.mem = x'.m.mem :=
  count_isolated (fits j) a a' e e' r r'

end FormLang.Sys.KDistance
