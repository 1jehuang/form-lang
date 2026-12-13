import FormLang.Stage2.NativeFixedPoint

/-! A strict byte loader for the single ELF64 layout used by the native target.
This is a loading model, not a claim about firmware or boot-stub execution. -/
namespace FormLang.Stage2.NativeLoader
open Backend.Rv64

structure Loaded where
  entry : Nat
  base : Nat
  segment : List UInt8

/-- Accept just ELF64 little-endian RISC-V ET_EXEC with entry at RAM, one RWX
PT_LOAD at file offset 4096 mapped to RAM, no BSS, and no section headers.
Match both 64-bit sizes against the actual remaining byte count. -/
private def elfPrefix (n : Nat) : List UInt8 :=
  let header := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0].map (·.toUInt8) ++ le 0 8 ++
    le 2 2 ++ le 0xf3 2 ++ le 1 4 ++ le RAM 8 ++ le 64 8 ++ le 0 8 ++ le 0 4 ++
    le 64 2 ++ le 56 2 ++ le 1 2 ++ le 64 2 ++ le 0 2 ++ le 0 2
  let ph := le 1 4 ++ le 7 4 ++ le 4096 8 ++ le RAM 8 ++ le RAM 8 ++ le n 8 ++ le n 8 ++
    le 4096 8
  header ++ ph ++ List.replicate (4096 - 64 - 56) 0

def load (bytes : List UInt8) : Option Loaded :=
  let segment := bytes.drop 4096
  if segment.length < 2^64 ∧ bytes.take 4096 = elfPrefix segment.length then
    some ⟨RAM, RAM, segment⟩
  else none

private theorem elfPrefix_length (n : Nat) : (elfPrefix n).length = 4096 := by
  simp only [elfPrefix, List.length_append, le, List.length_map, List.length_range,
    List.length_replicate]
  rfl

private theorem elf_bytes (img : ByteArray) : (elf img).data.toList =
    elfPrefix img.size ++ img.data.toList := by
  unfold elf
  simp only [ByteArray.data_append, Array.toList_append]
  rfl

theorem load_elf (img : ByteArray) (size : img.size < 2^64) :
    load (elf img).data.toList = some ⟨RAM, RAM, img.data.toList⟩ := by
  rw [elf_bytes]
  unfold load
  have len := elfPrefix_length img.size
  rw [← len, List.drop_left, List.take_left]
  dsimp only
  rw [Array.length_toList]
  change (if img.size < 2^64 ∧ elfPrefix img.size = elfPrefix img.size then _ else _) = _
  rw [ite_eq_left ⟨size, rfl⟩]

/-- No accepted bytes are discarded except the canonical ELF header page. -/
theorem load_sound {bytes : List UInt8} {image : Loaded} (ok : load bytes = some image) :
    image.entry = RAM ∧ image.base = RAM ∧ image.segment.length < 2^64 ∧
    bytes = (elf ⟨image.segment.toArray⟩).data.toList := by
  unfold load at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨rfl, rfl, h.1, ?_⟩
    rw [elf_bytes]
    simp only [ByteArray.size, List.size_toArray]
    rw [← h.2, List.take_append_drop]
  · contradiction

private theorem words_length (ws : List Nat) : (words32 ws).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    unfold words32 at *
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul,
      show (le x 4).length = 4 from rfl, Nat.add_comm]

private theorem boot_layout (ws : List Nat) : ∃ pre : List UInt8, pre.length = 0x4000 ∧
    (NativeElf.bootImage ws).data.toList = pre ++ words32 ws := by
  unfold NativeElf.bootImage
  simp only [words32, List.flatMap_append]
  refine ⟨_, ?_, rfl⟩
  rw [← words32, words_length]
  let read (m : Nat → Nat) (p n : Nat) := (List.range n).map fun i => m (p+i)
  have length (m : Nat → Nat) (p n : Nat) : (read m p n).length = n := by
    unfold read
    rw [List.length_map, List.length_range]
  exact congrArg (· * 4) (length _ _ 4096)

theorem boot_payload (ws : List Nat) :
    (NativeElf.bootImage ws).data.toList.drop 0x4000 = words32 ws := by
  obtain ⟨pre, len, eq⟩ := boot_layout ws
  rw [eq, ← len, List.drop_left]

theorem load_compilerImage (P : List RInstr) (size : P.length * 4 ≤ 0xec000) :
    load (NativeBootstrap.compilerImage P).data.toList =
      some ⟨RAM, RAM, (NativeElf.bootImage (P.map RInstr.encode)).data.toList⟩ := by
  apply load_elf
  obtain ⟨pre, len, eq⟩ := boot_layout (P.map RInstr.encode)
  rw [show ∀ b : ByteArray, b.size = b.data.size from fun _ => rfl]
  rw [← Array.length_toList, eq, List.length_append, len, words_length, List.length_map]
  omega

theorem compiler_payload (P : List RInstr) (size : P.length * 4 ≤ 0xec000) :
    (load (NativeBootstrap.compilerImage P).data.toList).map
      (fun image => image.segment.drop 0x4000) = some (words32 (P.map RInstr.encode)) := by
  rw [load_compilerImage P size]
  simp only [Option.map_some, boot_payload]

end FormLang.Stage2.NativeLoader
