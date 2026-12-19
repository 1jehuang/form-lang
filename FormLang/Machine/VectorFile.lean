import FormLang.Machine.VectorCheck

/-! The ELF header depends on the *length*, not the contents, of the patched
words. Thus overwriting the reservation payload preserves the reset and
monitor prefix exactly. -/
namespace FormLang.Machine.VectorFile
open Stage2 Backend.Rv64 Stage2.NativeBootstrap Stage2.NativeTrapRun Stage2.ProofVector

private def elfPrefix (n : Nat) : List UInt8 :=
  let header := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0].map (·.toUInt8) ++ le 0 8 ++
    le 2 2 ++ le 0xf3 2 ++ le 1 4 ++ le RAM 8 ++ le 64 8 ++ le 0 8 ++ le 0 4 ++
    le 64 2 ++ le 56 2 ++ le 1 2 ++ le 64 2 ++ le 0 2 ++ le 0 2
  let ph := le 1 4 ++ le 7 4 ++ le 4096 8 ++ le RAM 8 ++ le RAM 8 ++ le n 8 ++ le n 8 ++
    le 4096 8
  header ++ ph ++ List.replicate (4096 - 64 - 56) 0

private theorem elfPrefix_length (n : Nat) : (elfPrefix n).length = 4096 := by
  simp only [elfPrefix, List.length_append, le, List.length_map, List.length_range,
    List.length_replicate]
  rfl

private theorem elf_bytes (img : ByteArray) : (elf img).data.toList =
    elfPrefix img.size ++ img.data.toList := by
  unfold elf
  simp only [ByteArray.data_append, Array.toList_append]
  rfl

theorem loaded (img : ByteArray) : (elf img).data.toList.drop 4096 = img.data.toList := by
  rw [elf_bytes,List.drop_left' (elfPrefix_length img.size)]

private theorem words_length (ws : List Nat) : (words32 ws).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    unfold words32 at *
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul,
      show (le x 4).length = 4 from rfl, Nat.add_comm]

private theorem fixedLength (m : Nat → Nat) (p n : Nat) :
    (words32 (((List.range n).map fun i => m (p+i)) ++ [])).length = n * 4 := by
  rw [words_length, List.length_append, List.length_map, List.length_range, List.length_nil, Nat.add_zero]

private theorem bootLen : (NativeElf.bootImage []).data.toList.length = 0x4000 := by
  unfold NativeElf.bootImage
  rw [List.toList_toArray]
  exact fixedLength _ _ 4096

private theorem bootBytes (ws : List Nat) : (NativeElf.bootImage ws).data.toList =
    (NativeElf.bootImage []).data.toList ++ words32 ws := by
  simp only [NativeElf.bootImage,List.toList_toArray,List.append_nil,words32,List.flatMap_append]

theorem fixedPrefix (ws : List Nat) :
    (NativeElf.bootImage []).data.toList.take 0x4000 =
      (NativeElf.bootImage ws).data.toList.take 0x4000 := by
  rw [bootBytes ws,List.take_left' bootLen,List.take_of_length_le (Nat.le_of_eq bootLen)]

private def filePrefix (n : Nat) :=
  elfPrefix (0x4000 + n * 4) ++ (NativeElf.bootImage []).data.toList

private theorem filePrefixLen (n : Nat) : (filePrefix n).length = 0x5000 := by
  rw [filePrefix, List.length_append, elfPrefix_length, bootLen]

private theorem layout (ws : List Nat) : (elf (NativeElf.bootImage ws)).data.toList =
    filePrefix ws.length ++ words32 ws := by
  have eq := bootBytes ws
  have size : (NativeElf.bootImage ws).size = 0x4000 + ws.length * 4 := by
    have h := congrArg List.length eq
    rw [List.length_append, bootLen, words_length, Array.length_toList] at h
    exact h
  rw [elf_bytes, size, eq, filePrefix, List.append_assoc]

theorem payload (ws : List Nat) :
    (elf (NativeElf.bootImage ws)).data.toList.drop 0x5000 = words32 ws := by
  rw [layout, List.drop_left' (filePrefixLen _)]

private theorem fits_append (a b : List UInt8) (ha : a.length = 0x5000)
    (hb : b.length ≤ 0xec000) : Fits (a ++ b) := by
  unfold Fits DIGITS
  simp only [List.length_drop, List.length_append]
  omega

theorem written {xs : List RInstr} {code : List Nat}
    (sz : xs.length * 4 ≤ 0xec000) (eq : code.length = xs.length) :
    candidate xs code = (elf (NativeElf.bootImage code)).data.toList ∧
    Fits (candidate xs code) := by
  have same : candidate xs code = filePrefix xs.length ++ words32 code := by
    unfold candidate compilerImage
    rw [layout, List.length_map, List.take_left' (filePrefixLen xs.length)]
  constructor
  · exact same.trans (by rw [layout, eq])
  · rw [same]
    apply fits_append _ _ (filePrefixLen xs.length)
    rw [words_length,eq]
    exact sz

end FormLang.Machine.VectorFile