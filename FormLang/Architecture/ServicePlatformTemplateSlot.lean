import FormLang.Backend.X64Placement

namespace FormLang.Architecture.ServicePlatformTemplateSlot
open Backend.X64 Sys.KBootPages

/-- One-byte program with gas 1 in the paired launcher's 259-word format. -/
def record (arg op : UInt8) : ByteArray :=
  let record : ByteArray := ⟨Array.replicate (259 * 8) 0⟩
  (((record.set! 0 arg).set! 8 1).set! 16 1).set! 24 op

def stage (b : ByteArray) (t : Tenant) (arg op : UInt8) : ByteArray :=
  let off := Placement.fileBase t
  b.extract 0 off ++ record arg op ++ b.extract (off + (record arg op).size) b.size

theorem bytes (arg op : UInt8) : (record arg op).data.toList =
    [arg,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,op] ++ List.replicate 2047 0 := by
  simp only [record, ByteArray.set!, Array.toList_set!, Array.toList_replicate]
  rfl

theorem write {b : ByteArray} (t : Tenant) (arg op : UInt8) {pre old post : List UInt8}
    (h : b.data.toList = pre ++ old ++ post) (a : pre.length = Placement.fileBase t)
    (n : old.length = 2072) :
    (stage b t arg op).data.toList = pre ++ (record arg op).data.toList ++ post := by
  have size : (record arg op).size = old.length := by
    rw [← ByteArray.size_data, ← Array.length_toList, bytes, List.length_append,
      List.length_replicate, n]
    rfl
  have total : b.size = (pre ++ old).length + post.length := by
    change b.data.size = _
    rw [← Array.length_toList, h, List.length_append]
  simp only [stage, ByteArray.toList_data_append, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, h, ← a, size, total, List.drop_zero, Nat.sub_zero]
  have offset : pre.length + old.length = (pre ++ old).length := List.length_append.symm
  rw [offset, List.drop_left, Nat.add_sub_cancel_left, List.take_length,
    List.append_assoc pre old post, List.take_left]

end FormLang.Architecture.ServicePlatformTemplateSlot
