import FormLang.Stage2.LinuxPackDispatch

/-! Algebra for one translated access. Prove the packed-word digit laws
for arbitrary widths and offsets rather than testing pairs of lanes. -/
namespace FormLang.Stage2.LinuxPack
open Isa (getB putB)
open Backend.Rv64 (le)
open HostPacking (Width)
open Artifact (Bytes)

def digit (v i : Nat) : UInt8 := (getB v i 1).toUInt8

@[simp] theorem le_length (v k : Nat) : (le v k).length = k := by simp [le]

theorem le_at (v k i : Nat) (hi : i < k) : (le v k)[i]? = some (digit v i) := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [le,digit,getB,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

/-- The i-th byte of the k-byte field is the (o+i)-th physical digit. -/
theorem digit_field (v o k i : Nat) (hi : i < k) :
    digit (getB v o k) i = digit v (o+i) := by
  have dv : 256^i * 256^1 ∣ 256^k := by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow _ hi
  unfold digit getB
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ dv,Nat.mod_mul_right_div_self]

theorem le_low (v k : Nat) : le (v % 256^k) k = le v k := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [le_length] at hi
  have d := digit_field v 0 k i hi
  simp only [getB,Nat.pow_zero,Nat.div_one,Nat.zero_add] at d
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,le_at _ _ _ hi,le_at _ _ _ hi,d]

private theorem put_low (v o k w : Nat) : putB v o k w % 256^o = v % 256^o := by
  rw [putB,Nat.add_mul_mod_self_right,Nat.mul_comm (getB v o k)]
  exact Nat.sub_mul_mod (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _))
    (Nat.mul_div_le v _))

private theorem put_div (v o k w : Nat) :
    putB v o k w / 256^o = 256^k * (v / 256^o / 256^k) + w % 256^k := by
  rw [putB,Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),Nat.mul_comm (getB v o k),
    Nat.sub_mul_div,getB,Nat.sub_eq_of_eq_add' (Nat.mod_add_div (v / 256^o) (256^k)).symm]

theorem field_put (v o k w : Nat) : getB (putB v o k w) o k = w % 256^k := by
  rw [getB,put_div,Nat.mul_add_mod_self_left,Nat.mod_mod]

theorem digit_put_away (v o k w j : Nat) (away : j < o ∨ o+k ≤ j) :
    digit (putB v o k w) j = digit v j := by
  unfold digit getB
  rcases away with lo | hi
  · have dv : 256^j * 256^1 ∣ 256^o := by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow _ lo
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mod_of_dvd _ dv,put_low,
      Nat.mod_mod_of_dvd _ dv,Nat.mod_mul_right_div_self]
  · have high : putB v o k w / 256^(o+k) = v / 256^(o+k) := by
      have pos : 0 < 256^k := Nat.pow_pos (by decide)
      rw [Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,put_div,
        Nat.mul_add_div pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.add_zero]
    obtain ⟨u,eq⟩ := Nat.pow_dvd_pow 256 hi
    rw [eq,← Nat.div_div_eq_div_mul,high,Nat.div_div_eq_div_mul]

/-- A right inverse on one bounded host word, from the existing packing
specification. This excludes truncation when interpreting a load. -/
theorem le_injective {k v w} (hw : Width k) (hv : v < 256^k) (hw' : w < 256^k)
    (same : le v k = le w k) : v = w := by
  have pack (a : Nat) (ha : a < 256^k) : HostPacking.pack k [a] = some (le a k) :=
    HostPacking.pack_exact.mpr ⟨hw,by simpa using ha,by simp⟩
  have h := HostPacking.unpack_pack (pack v hv)
  rw [same] at h
  have eq : [v] = [w] := h.symm.trans (HostPacking.unpack_pack (words := [w]) (pack w hw'))
  exact (List.cons.inj eq).1

/-- A packed payload or a list of full source cells, in address order. -/
def wire (k : Nat) (ws : List Nat) : Bytes := ws.flatMap (le · k)

@[simp] theorem wire_length (k : Nat) (ws : List Nat) : (wire k ws).length = k * ws.length := by
  induction ws with
  | nil => simp [wire]
  | cons w ws ih =>
    rw [wire,List.flatMap_cons,List.length_append,le_length,← wire,ih,List.length_cons,Nat.mul_succ]
    omega

theorem wire_cons (k w ws) : wire k (w::ws) = le w k ++ wire k ws := rfl

theorem wire_append (k u v) : wire k (u ++ v) = wire k u ++ wire k v := List.flatMap_append

end FormLang.Stage2.LinuxPack
