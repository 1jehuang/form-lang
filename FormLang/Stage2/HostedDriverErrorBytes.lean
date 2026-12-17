import FormLang.Stage2.HostedDriverErrorTable

/-! Exact payloads for the early compiler errors. Check just the required
prefix of the shipped UTF-8 resource. The existing literal and layout
proofs supply row validity and installation, including the LF to NUL edit. -/
namespace FormLang.Stage2.HostedDriver

-- As in HostedDriverCode, elaborate literals to lists, then check the
-- generated values against the actual resource in the kernel below.
local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toUTF8.data.toList.map UInt8.toNat))

/-- The early diagnostic without its separately written newline. Codes
outside the early return range are not covered by this table. -/
def errorBytes : Nat → List Nat
  | 21 => octets% "invalid compiler text span"
  | 22 => octets% "invalid import size or contents"
  | 23 => octets% "expected import NAME at start of module"
  | 24 => octets% "cyclic import"
  | 25 => octets% "import depth exceeded"
  | 26 => octets% "invalid import snapshot"
  | 27 => octets% "expected a regular sibling module"
  | 28 => octets% "expected Sys program or named registers followed by Form declarations"
  | 29 => octets% "imports must contain only explicit term declarations"
  | 30 => octets% "duplicate theorem name"
  | 31 => octets% "use requires an earlier logical theorem"
  | 32 => octets% "invalid or excessive module source or proof expansion"
  | 64 => octets% "could not read regular source file"
  | _ => []

namespace Table
open SelfHost SelfHost.Stage1

private def entries : Nat → List Nat → List (Nat × List Nat)
  | n+1, a :: b :: c :: _ :: xs =>
    ((Row.mk a b c []).id, xs.takeWhile (· != 10)) :: entries n ((xs.dropWhile (· != 10)).drop 1)
  | _, _ => []

private theorem cut {xs ys : List Nat} (clean : ∀ x ∈ xs, x ≠ 0 ∧ x ≠ 10) :
    (xs ++ 10 :: ys).takeWhile (· != 10) = xs ∧ (xs ++ 10 :: ys).dropWhile (· != 10) = 10 :: ys := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨body,tail⟩ := ih (fun y hy => clean y (.tail _ hy))
    have keep := bne_iff_ne.mpr (clean x (.head _)).2
    rw [List.cons_append,List.takeWhile_cons,List.dropWhile_cons,ite_eq_left keep,ite_eq_left keep,
      body,tail]
    exact ⟨rfl,rfl⟩

private theorem entries_raw {rs : List Row} {prev : Nat} (order : Ordered prev rs) (n : Nat) :
    entries n (raw rs) = (rs.take n).map (fun r => (r.id,r.value)) := by
  induction order generalizing n with
  | nil => cases n <;> rfl
  | cons valid _ _ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [raw_cons,Row.raw,List.cons_append,List.append_assoc,List.nil_append,
        entries,(cut valid.clean).1,(cut valid.clean).2,List.drop_succ_cons,List.drop_zero,
        ih,List.take_succ_cons,List.map_cons]
      rfl

-- Let the kernel consume the prefix without first building a byte array
-- or converting single-byte characters through UInt8 and back.
private theorem resourceOctets (s : String) : LinuxSeed.resourceWords s = s.toList.flatMap fun c =>
    if c.toNat ≤ 127 then [c.toNat] else (String.utf8EncodeChar c).map UInt8.toNat := by
  rw [LinuxSeed.resourceWords,String.toUTF8_eq_toByteArray,← String.utf8Encode_toList,
    List.utf8Encode,List.toList_data_toByteArray,List.map_flatMap]
  congr 1
  funext c
  split
  next small =>
    rw [String.utf8EncodeChar,Char.toNat_val,ite_eq_left small,List.map_singleton,
      UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  · rfl

set_option maxRecDepth 65536 in
private theorem earlyEntries :
    (entries 64 codes).filter (fun e => decide ((21 ≤ e.1 ∧ e.1 ≤ 32) ∨ e.1 = 64)) =
      (List.range' 21 12 ++ [64]).map (fun id => (id,errorBytes id)) := by
  rw [codes,resourceOctets,LinuxSeed.hostText,String.toList_ofList]
  apply eq_of_beq
  decide +kernel

theorem Literal.error_row {rs : List Row} (h : Literal codes rs) {id : Nat}
    (sel : (21 ≤ id ∧ id ≤ 32) ∨ id = 64) : ∃ r ∈ rs, r.id = id ∧ r.value = errorBytes id := by
  have eq := earlyEntries
  rw [h.exactWords,entries_raw h.ordered] at eq
  have hit : id ∈ List.range' 21 12 ++ [64] := by
    simp only [List.mem_append,List.mem_range'_1,List.mem_singleton]
    omega
  have mem := List.mem_map_of_mem (f := fun n => (n,errorBytes n)) hit
  rw [← eq,List.mem_filter] at mem
  obtain ⟨r,row,matchPair⟩ := List.mem_map.mp mem.1
  exact ⟨r,List.mem_of_mem_take row,Prod.mk.inj matchPair⟩

theorem Indexed.error_bytes {m : Mem} {t : St} (idx : Indexed m t) {id : Nat}
    (sel : (21 ≤ id ∧ id ≤ 32) ∨ id = 64) :
    t.mem (2000+id) = (errorBytes id).length ∧ At t.mem (t.mem (1000+id)) (errorBytes id) := by
  obtain ⟨rs,h,done⟩ := idx.layout
  obtain ⟨r,mem,rfl,value⟩ := h.error_row sel
  obtain ⟨pre,post,split⟩ := List.append_of_mem mem
  obtain ⟨ptr,len,words⟩ := done.layout pre r post split
  rw [ptr,len,← value]
  exact ⟨rfl,(At_append.mp words).1⟩

end Table
end FormLang.Stage2.HostedDriver
