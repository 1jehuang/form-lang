import FormLang.Machine.ObjectSpelling

namespace FormLang.Machine.ObjectScan
open Obj ObjectSpelling Isa Backend

theorem fetch {file : Bytes} {pre b rest : Octets} {n : Node}
    (e : file.toList = pre ++ b ++ rest) (r : Reads b n) :
    ObjectFetch.fetch file pre.length = some (n,pre.length+b.length) := by
  obtain ⟨lo,hi,dec⟩ := r
  have size := congrArg List.length e
  simp only [Array.length_toList, List.length_append] at size
  unfold ObjectFetch.fetch ObjectFetch.window
  rw [Array.toList_extract, e, List.append_assoc, List.extract, List.drop_left,
    Nat.add_sub_cancel_left, List.take_append, List.take_of_length_le hi, List.map_append, dec]
  simp [show pre.length + b.length ≤ file.size by omega, lo]

theorem scanned {file : Bytes} {pre rest : Octets} {xs : List Uop}
    (e : file.toList = pre ++ xs.flatMap op ++ rest) (g : Good xs) :
    Obj.scan file pre.length xs = some (pre.length+(xs.flatMap op).length) := by
  induction xs generalizing pre with
  | nil => simp [Obj.scan]
  | cons i xs ih =>
    have h : file.toList = pre ++ op i ++ (xs.flatMap op ++ rest) := by
      simpa [List.append_assoc] using e
    have tail := ih (pre := pre ++ op i) (by simpa [List.append_assoc] using h)
      (fun j hj => g j (List.mem_cons_of_mem _ hj))
    rw [Obj.scan, fetch h (g i (by simp))]
    simpa [Nat.add_assoc] using tail

end FormLang.Machine.ObjectScan
