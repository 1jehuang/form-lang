import FormLang.Stage2.HostedDriverTable
import FormLang.Stage2.HostedDriverLogCore

/-! Diagnostic spans in the slot 22 resource table at `options`. This uses
the installed layout, not an assumption about pointer or length values.
Preservation by later driver steps and service behavior are separate. -/
namespace FormLang.Stage2.HostedDriver.Table
open SelfHost SelfHost.Stage1

private theorem ascii {x : Nat} (small : x ≤ 127) : (Char.ofNat x).toNat = x := by
  rw [Char.ofNat,dite_eq_left (.inl (by omega))]
  rfl

private theorem encode {xs : List Nat} (small : ∀ x ∈ xs, x ≤ 127) :
    (xs.map Char.ofNat).flatMap String.utf8EncodeChar = xs.map UInt8.ofNat := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have le := small x (.head _)
    have enc : String.utf8EncodeChar (Char.ofNat x) = [UInt8.ofNat x] := by
      rw [String.utf8EncodeChar,Char.toNat_val,ascii le,ite_eq_left le]
    rw [List.map_cons,List.flatMap_cons,enc,List.singleton_append,List.map_cons]
    exact congrArg _ (ih (fun y hy => small y (.tail _ hy)))

-- Use the byte bound already checked for the table, rather than evaluating
-- a second UTF-8 encoding of the resource file.
private theorem chars {s : String} {rs : List Row} (h : Literal (LinuxSeed.resourceWords s) rs) :
    s.toList = (raw rs).map Char.ofNat := by
  have eq : s = String.ofList ((raw rs).map Char.ofNat) := by
    apply String.toByteArray_inj.mp
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [String.toByteArray_ofList,List.utf8Encode,List.toList_data_toByteArray,
      encode h.small,← h.exactWords]
    simp [LinuxSeed.resourceWords,Function.comp_def]
  rw [eq,String.toList_ofList]

-- Read just the IDs of a prefix. The existing layout already certifies
-- the header syntax, nonempty values and row separators.
private def headers : Nat → List Char → List Nat
  | n+1, a :: b :: c :: _ :: xs =>
    (Row.mk a.toNat b.toNat c.toNat []).id :: headers n ((xs.dropWhile (· != '\n')).drop 1)
  | _, _ => []

private theorem nextRow {xs : List Nat} {ys : List Char} (clean : ∀ x ∈ xs, x ≠ 0 ∧ x ≠ 10) :
    ((xs.map Char.ofNat ++ Char.ofNat 10 :: ys).dropWhile (· != '\n')).drop 1 = ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne : Char.ofNat x ≠ '\n' := by
      rw [Char.ofNat]
      split
      · exact fun h => (clean x (.head _)).2 (congrArg Char.toNat h)
      · decide
    rw [List.map_cons,List.cons_append,List.dropWhile_cons,ite_eq_left (bne_iff_ne.mpr ne)]
    exact ih (fun y hy => clean y (.tail _ hy))

private theorem ordered_headers {rs : List Row} {prev : Nat} (h : Ordered prev rs) (n : Nat) :
    headers n ((raw rs).map Char.ofNat) = (rs.take n).map Row.id := by
  induction h generalizing n with
  | nil => cases n <;> rfl
  | cons valid _ _ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have digit {x : Nat} (d : Digit x) := ascii (Nat.le_trans d.2 (by decide))
      simp only [raw_cons,Row.raw,List.map_append,List.map_cons,
        List.cons_append,List.append_assoc,List.nil_append,headers,nextRow valid.clean,
        ih,List.take_succ_cons,digit valid.first,digit valid.second,digit valid.third]
      rfl

-- One closed check, stopping after ID 140. IDs 100..126 are the data
-- templates between the last contiguous diagnostics and the CLI options.
set_option maxRecDepth 65536 in
private theorem prefix_headers :
    headers 135 LinuxSeed.hostText.toList =
      List.range' 1 97 ++ List.range' 99 28 ++ List.range' 131 10 := by
  rw [LinuxSeed.hostText,String.toList_ofList]
  decide +kernel

private theorem row_literal {rs : List Row} {m : Mem} {t : St} {r : Row}
    (h : Literal codes rs) (done : Complete m 0 300000 rs t) (mem : r ∈ rs) :
    LogLiteral t.mem r.id := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem mem
  obtain ⟨ptr,len,words⟩ := done.layout pre r post split
  have size := h.size
  rw [h.exactWords,split,raw_append,raw_cons,List.length_append,List.length_append,r.size] at size
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [len]
    exact List.length_pos_iff.mpr (h.ordered.member mem).1.nonempty
  · rw [ptr,len]
    intro i hi
    rw [(At_append.mp words).1 i hi]
    have inside : r.value[i] ∈ raw rs := by
      rw [split,raw_append,raw_cons]
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (by simp [Row.raw]))))
    exact Nat.lt_of_le_of_lt (h.small _ inside) (by decide)

/-- `host.txt` skips 098 between 097 and 099. ID 140 is the theorem label. -/
theorem Indexed.error {m : Mem} {t : St} (idx : Indexed m t) {id : Nat}
    (sel : (21 ≤ id ∧ id ≤ 97) ∨ id = 99 ∨ id = 140) : LogLiteral t.mem id := by
  obtain ⟨rs,h,done⟩ := idx.layout
  have ids := prefix_headers
  rw [chars (s := LinuxSeed.hostText) h,ordered_headers h.ordered] at ids
  have hit : id ∈ (rs.take 135).map Row.id := by
    rw [ids]
    simp only [List.mem_append,List.mem_range'_1]
    omega
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
  exact row_literal h done (List.mem_of_mem_take mem)

end FormLang.Stage2.HostedDriver.Table
