import FormLang.Stage2.HostPortWindow

/-!
# All forty bytes of a host store

Up through the indexed MOV the guest proof applies verbatim. The host
trailer compares EAX, skips by nine or executes E8 rel32, and has four
separate NOPs where the service returns. Neither the CALL target nor the
continuation is supplied by a source-level control-flow annotation.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxSeed
open LinuxExec (Op Block bankDisp guardOps ops digits)
open Backend.X64 (le le_succ leN_le rel4 rel4_app)

variable {bs : Bytes} {ip a b : Nat}

def stem (ip a b : Nat) : List Op :=
  .loadA (bankDisp a) :: .loadD (bankDisp b) :: (guardOps ip ++ [.storeAt])

def trailer : List Op := [.cmpEax 9999, .jne 9]

/-- E8 followed by a signed little-endian dword. `rel4` needs all four
bytes and ignores the suffix. Other encodings use `LinuxExec.fetch`. -/
def fetchCall (bs : Bytes) (ip : Nat) : Option Int :=
  match (bs.drop ip).map UInt8.toNat with
  | 0xe8 :: rest => rel4 rest
  | _ => none

structure Site (bs : Bytes) (ip : Nat) : Prop where
  lo : 2560 ≤ ip
  hi : ip < 6400000
  store : ∃ a b, supported (.basic (.st a b)) = true ∧
    slice bs ip 40 = bytes (slot true ip (.basic (.st a b))).words

private def first (s : Slot) := (bytes [s.x,s.y,s.z]).map UInt8.toNat

private theorem split (s : Slot) : (bytes s.words).map UInt8.toNat =
    first s ++ (digits s.u 8 ++ digits s.v 8) := by
  simp [first, Slot.words, bytes, digits]

private theorem shared (lo : 2560 ≤ ip) (ok : supported (.basic (.st a b)) = true) :
    first (slot true ip (.basic (.st a b))) = (stem ip a b).flatMap Op.enc := by
  obtain ⟨pad,wire⟩ := LinuxExec.slot_bytes lo ok
  have ordinary : ops ip (.basic (.st a b)) = stem ip a b ++ [.jmp8 14] := rfl
  rw [split,ordinary,List.flatMap_append,List.append_assoc] at wire
  have len : (first (slot false ip (.basic (.st a b)))).length =
      ((stem ip a b).flatMap Op.enc).length := by
    rw [first,List.length_map,bytes_length]; rfl
  exact List.append_inj_left wire len

private theorem wire (lo : 2560 ≤ ip) (ok : supported (.basic (.st a b)) = true) :
    let s := slot true ip (.basic (.st a b))
    (bytes s.words).map UInt8.toNat =
      (stem ip a b ++ trailer).flatMap Op.enc ++ (0xe8 :: digits s.v 8) := by
  have cmp : digits 16720023734452686653 8 = trailer.flatMap Op.enc ++ [0xe8] := by decide +kernel
  dsimp only
  rw [split,shared lo ok,List.flatMap_append,List.append_assoc]
  erw [cmp,List.append_assoc]

theorem store_block (lo : 2560 ≤ ip) (ok : supported (.basic (.st a b)) = true)
    (bytesAt : slice bs ip 40 = bytes (slot true ip (.basic (.st a b))).words) :
    Block bs ip (stem ip a b ++ trailer) :=
  Block.of_slice bytesAt ⟨_,wire lo ok⟩

private theorem halves (v : Nat) : digits v 8 = digits v 4 ++ digits (v / 2^32) 4 := by
  unfold digits
  rw [le_succ v 7,le_succ _ 6,le_succ _ 5,le_succ _ 4,
    le_succ v 3,le_succ (v/256) 2,le_succ (v/256/256) 1,le_succ (v/256/256/256) 0]
  simp only [Nat.div_div_eq_div_mul]
  rfl

/-- The displacement is read by the usual x86 decoder, not obtained by
computing an inverse relocation from the desired target. -/
theorem Site.decoded (site : Site bs ip) :
    fetchCall bs (ip+31) = some (0x180 - ((ip+36 : Nat) : Int)) ∧
    Block bs (ip+36) (List.replicate 4 .nop) := by
  obtain ⟨a,b,ok,atPC⟩ := site.store
  let s := slot true ip (.basic (.st a b))
  have suffix : ∃ tail, (bs.drop (ip+31)).map UInt8.toNat = 0xe8 :: (digits s.v 8 ++ tail) := by
    refine ⟨((bs.drop ip).drop 40).map UInt8.toNat, ?_⟩
    have eq := congrArg (List.map UInt8.toNat) atPC
    rw [wire site.lo ok] at eq
    rw [← List.drop_drop,List.map_drop,← List.take_append_drop 40 (bs.drop ip),List.map_append]
    rw [slice] at eq
    rw [eq,List.append_assoc,List.drop_left' (show ((stem ip a b ++ trailer).flatMap Op.enc).length = 31 from rfl)]
    rw [List.take_append_drop]
    rfl
  obtain ⟨tail,eq⟩ := suffix
  have high : s.v / 2^32 = 0x90909090 := by
    have := site.lo; have := site.hi
    change (10416984886257647616 + 4294967296 + 384 - ip - 36) / 2^32 = _
    omega
  rw [halves,high,List.append_assoc] at eq
  have len : (digits s.v 4).length = 4 := by rw [digits,List.length_map,Backend.X64.le_len]
  constructor
  · rw [fetchCall,eq]
    change rel4 (digits s.v 4 ++ _) = _
    rw [rel4_app _ _ len, digits,leN_le]
    have target : (ip : Int) + 36 + signed (s.v % 2^32) = 0x180 :=
      (memory_targets site.lo site.hi a b true).2.2.2
    change some (signed (s.v % 2^32)) = _
    have solve (v : Int) (h : (ip : Int) + 36 + v = 0x180) :
        some v = some (0x180 - ((ip+36 : Nat) : Int)) := congrArg some (by omega)
    exact solve _ target
  · refine ⟨tail,?_⟩
    rw [show ip+36 = ip+31+5 by omega, ← List.drop_drop,List.map_drop,eq,List.drop_succ_cons,
      List.drop_left' len]
    rfl

end FormLang.Stage2.HostPort
