import FormLang.Stage2.HostedFileDataContract

/-! Command 5 overwrites a byte prefix, not a word prefix. Clearing one
word before the command suffices for the entire *inclusive* comparison,
including a fully untouched word on an aligned or empty transfer. -/
namespace FormLang.Stage2.HostedFile.Data
open Artifact (Bytes)
open HostPacking (value unpack paddedWord)

private theorem unpack_get (bs : Bytes) (n i : Nat) (hi : i < n) :
    (unpack 8 bs n)[i]'(by rwa [LinuxPack.unpack_length]) = value ((bs.drop (8*i)).take 8) := by
  induction n generalizing bs i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (unpack 8 (bs.drop 8) n)[i]'(by rw [LinuxPack.unpack_length]; omega) = _
      rw [ih _ _ (Nat.lt_of_succ_lt_succ hi), List.drop_drop, Nat.mul_succ, Nat.add_comm 8]

private theorem written_word (m : Mem) (a : Nat) (bs : Bytes) (i : Nat)
    (hi : i < (bs.length+7)/8) :
    putBytes m a bs (a+i) =
      value (((bs ++ (octets m a ((bs.length+7)/8)).drop bs.length).drop (8*i)).take 8) := by
  rw [putBytes, place_get (by rwa [LinuxPack.unpack_length]), unpack_get _ _ _ hi]

private theorem octets_succ (m : Mem) (a n : Nat) :
    octets m a (n+1) = octets m a n ++ Backend.Rv64.le (m (a+n)) 8 := by
  simp only [octets, HostPath.cells, List.range_succ, List.map_append, List.map_singleton,
    LinuxPack.wire_append, LinuxPack.wire_cons]
  rfl

private theorem zero_tail {m : Mem} {a : Nat} {bs : Bytes}
    (zero : m (a+bs.length/8) = 0) :
    (octets m a (bs.length/8 + 1)).drop bs.length = List.replicate (8 - bs.length%8) 0 := by
  rw [octets_succ, zero, show Backend.Rv64.le 0 8 = List.replicate 8 0 from rfl,
    List.drop_append, List.drop_eq_nil_of_le (by rw [octets_length]; omega),
    List.nil_append, List.drop_replicate, octets_length, Nat.mod_eq_sub_mul_div]

/-- The exact RAM words used by `compare`. No cleanliness is required of
other scratch locations, nor any preexisting contents of the source. -/
theorem putBytes_padded {m : Mem} {a : Nat} {bs : Bytes}
    (zero : m (a+bs.length/8) = 0) (i : Nat) (hi : i ≤ bs.length/8) :
    putBytes m a bs (a+i) = paddedWord bs i := by
  by_cases full : bs.length%8 = 0
  · by_cases last : i = bs.length/8
    · rw [last, HostPacking.paddedWord_aligned full, putBytes_frame (.inr (by omega)), zero]
    have inside : 8*i + 8 ≤ bs.length := by omega
    rw [written_word _ _ _ _ (by omega), paddedWord, HostPacking.block, HostPacking.pad,
      List.take_drop, List.take_drop, List.take_append_of_le_length inside,
      List.take_append_of_le_length inside]
  · rw [written_word _ _ _ _ (by omega), show (bs.length+7)/8 = bs.length/8 + 1 by omega,
      zero_tail zero]
    rfl

end FormLang.Stage2.HostedFile.Data
