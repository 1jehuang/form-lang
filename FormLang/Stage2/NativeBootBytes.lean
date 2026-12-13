import FormLang.Stage2.NativeReadback

/-! Byte-accurate readback of the fixed portion of the loaded native image.
This checks the actual segment, not the execution of either stub. -/
namespace FormLang.Stage2.NativeBootstrap
open Backend.Rv64 NativeLoader

-- As in NativeMapping, use the writer's proved layout without reducing its updates.
open Lean in
local macro "layout%" n:ident : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.NativeElfProof 0 ++ (`FormLang.Stage2.NativeElf ++ n.getId)))

def stubBytes (ws : List Nat) : List UInt8 :=
  words32 ws ++ List.replicate (2048 - (words32 ws).length) 0

theorem compiler_layout (P : List RInstr) (size : P.length * 4 ≤ 0xec000) :
    load (compilerImage P).data.toList = some ⟨RAM, RAM,
      stubBytes (boot (RAM+0x800)) ++ stubBytes handler ++
      pageTables.toList.flatMap (le · 8) ++ words32 (P.map RInstr.encode)⟩ := by
  rw [load_compilerImage P size, NativeElf.bootImage]
  simp only [layout% words_append, layout% fixed_bytes]
  rw [show (layout% padded) = stubBytes from rfl,
    show (layout% boot) = boot (RAM+0x800) from rfl,
    show (layout% tableBytes) = pageTables.toList.flatMap (le · 8) from rfl]

def bootWords (file : List UInt8) : Option (List Nat) :=
  ((load file).map fun img => img.segment.take (4 * (boot (RAM+0x800)).length)).bind read32

def handlerWords (file : List UInt8) : Option (List Nat) :=
  ((load file).map fun img => (img.segment.drop 0x800).take (4 * handler.length)).bind read32

def tableWords (file : List UInt8) : Option (List Nat) :=
  ((load file).map fun img => (img.segment.drop 0x1000).take 0x3000).bind read32

private theorem read_stub (ws : List Nat) (tail : List UInt8) (bound : ∀ w ∈ ws, w < 2^32) :
    read32 ((stubBytes ws ++ tail).take (4 * ws.length)) = some ws := by
  rw [stubBytes, List.append_assoc, Nat.mul_comm, ← layout% words_length, List.take_left]
  exact read_words bound

theorem reload_boot (P : List RInstr) (size : P.length * 4 ≤ 0xec000) :
    bootWords (compilerImage P).data.toList = some (boot (RAM+0x800)) := by
  rw [bootWords, compiler_layout P size]
  rw [Option.map_some, Option.bind_some]
  dsimp only
  rw [List.append_assoc, List.append_assoc]
  apply read_stub
  decide +kernel

private theorem stub_len (ws : List Nat) (fits : ws.length ≤ 512) :
    (stubBytes ws).length = 0x800 := (layout% padded_len) ws fits

private theorem boot_len : (stubBytes (boot (RAM+0x800))).length = 0x800 :=
  stub_len _ (layout% boot_fits)

theorem reload_handler (P : List RInstr) (size : P.length * 4 ≤ 0xec000) :
    handlerWords (compilerImage P).data.toList = some handler := by
  rw [handlerWords, compiler_layout P size]
  rw [Option.map_some, Option.bind_some]
  dsimp only
  rw [List.append_assoc, List.append_assoc]
  rw [List.drop_left' boot_len]
  apply read_stub
  decide +kernel

private theorem read_entries (xs : List Nat) (bound : ∀ x ∈ xs, x < 2^32) :
    read32 (xs.flatMap (le · 8)) = some (xs.flatMap fun x => [x, 0]) := by
  have bytes : xs.flatMap (le · 8) = words32 (xs.flatMap fun x => [x, 0]) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forall_mem_cons] at bound
      rw [List.flatMap_cons, List.flatMap_cons (f := fun x => [x, 0]), layout% words_append,
        ih bound.2, (layout% le_size) _ bound.1]
      simp only [words32, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [bytes]
  apply read_words
  intro w hw
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact bound _ hx
  · decide

private theorem table_length : (pageTables.toList.flatMap (le · 8)).length = 0x3000 := by
  have h := layout% table_len
  rw [show (layout% tableBytes) = pageTables.toList.flatMap (le · 8) from rfl] at h
  exact h

/-- Each Sv39 entry occupies two little-endian words. Its upper word is zero
for every entry of the actual production table. -/
theorem reload_tables (P : List RInstr) (size : P.length * 4 ≤ 0xec000) :
    tableWords (compilerImage P).data.toList = some (pageTables.toList.flatMap fun x => [x, 0]) := by
  have len : (stubBytes (boot (RAM+0x800)) ++ stubBytes handler).length = 0x1000 := by
    rw [List.length_append, boot_len, stub_len handler (layout% handler_fits)]
  rw [tableWords, compiler_layout P size, Option.map_some, Option.bind_some]
  dsimp only
  rw [List.append_assoc, List.drop_left' len, List.take_left' table_length]
  apply read_entries
  rw [layout% tables_list]
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact (layout% pte_bound) i

end FormLang.Stage2.NativeBootstrap
