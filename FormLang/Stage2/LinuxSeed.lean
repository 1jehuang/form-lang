import FormLang.Stage2.LinuxSeedDecode

/-! Observable consequences of accepting the raw Linux seed. Read actual
file slices and reconstruct the entire little-endian input of the Linux
backend, including all fields of the compiler's four-word instructions.
This specifies an artifact format, not execution by Linux or x86-64. -/
namespace FormLang.Stage2.LinuxSeed
open Isa
open Artifact (Bytes)

/-- All fixed and variable sections. Offsets for the last two are computed
from the decoded instructions, with no independently supplied sizes. -/
structure Sections (bs : Bytes) (b : Bundle) : Prop where
  file : bs.length = b.size
  header : slice bs 0 256 = bytes (LinuxSeed.header bs.length)
  launcher : slice bs 0x100 624 = bytes LinuxSeed.launcher
  port : portImage bs = some LinuxPort.code
  descriptor : slice bs 0x400 16 = bytes [imageBase + offset b.modules, b.resources.length]
  entries : slice bs 0x800 512 = bytes (table b.modules)
  payload : slice bs 2560 (span b.modules) = bytes (emitModules 2560 b.modules)
  resources : slice bs (offset b.modules) (8*b.resources.length) = bytes b.resources
  endOfFile : offset b.modules + 8*b.resources.length = bs.length

theorem sections {bs b} (ok : decode bs = some b) : Sections bs b := by
  have wire := (decode_exact.mp ok).2
  have file : bs.length = b.size := by rw [wire, serialize_length]
  let desc := [imageBase + offset b.modules, b.resources.length]
  let head := preamble b.size (imageBase + offset b.modules) b.resources.length
  let code := emitModules 2560 b.modules
  let tail := table b.modules ++ code ++ b.resources
  have pre : bs = bytes (head ++ tail) := by
    simp only [wire, serialize, layout, head, code, tail, List.append_assoc]
  have launch : slice bs 0x100 624 = bytes launcher := by
    apply slice_bytes (l := header b.size)
      (r := List.replicate 18 0 ++ desc ++ List.replicate 126 0 ++ tail)
    · simp only [pre, head, preamble, desc, List.append_assoc]
    · rw [header_length]
    · rw [launcher_length]
  refine ⟨file, ?_, launch, port_decodes launch, ?_, ?_, ?_, ?_, file.symm⟩
  · rw [file]
    apply slice_bytes (l := [])
      (r := launcher ++ List.replicate 18 0 ++ desc ++ List.replicate 126 0 ++ tail)
    · simp only [pre, head, preamble, desc, List.nil_append, List.append_assoc]
    · rfl
    · rw [header_length]
  · apply slice_bytes (l := header b.size ++ launcher ++ List.replicate 18 0)
      (r := List.replicate 126 0 ++ tail)
    · simp only [pre, head, preamble, List.append_assoc]
    · simp [header_length, launcher_length]
    · rfl
  · apply slice_bytes (l := head) (r := code ++ b.resources)
    · simp only [pre, tail, List.append_assoc]
    · rw [show head.length = 256 from preamble_length ..]
    · rw [table_length]
  · apply slice_bytes (l := head ++ table b.modules) (r := b.resources)
    · exact wire
    · simp [head, preamble_length, table_length]
    · exact emitModules_length ..
  · apply slice_bytes (l := head ++ table b.modules ++ code) (r := [])
    · rw [List.append_nil]; exact wire
    · simp only [head, code, List.length_append, preamble_length, table_length, offset]
      have := emitModules_length 2560 b.modules; omega
    · rfl

/-- The stage file passed through `--kind form`, without the two frame words. -/
def Module.stage (m : Module) := bytes (assemble m.code)

private theorem supported_words {i} (ok : supported i = true) : ∀ w ∈ encode i, w < 2^64 := by
  intro w hw
  cases i with
  | basic b => cases b <;> simp [supported, encode] at ok hw <;> omega
  | bz | jmp => simp [supported, encode, encInt] at ok hw; split at hw <;> omega

theorem Module.Valid.words {m} (ok : Module.Valid m) : ∀ w ∈ assemble m.code, w < 2^64 := by
  intro w hw
  obtain ⟨i, hi, field⟩ := List.mem_flatMap.mp hw
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
  exact supported_words (checkCode_at ok.2.2.2 k hk).1 w field

theorem Module.Valid.stage_exact {m} (ok : Module.Valid m) :
    HostPacking.pack 8 (assemble m.code) = some m.stage ∧ m.stage.length = 32*m.code.length ∧
    unpack m.stage = assemble m.code ∧ decodeAll (unpack m.stage) = some m.code := by
  have read : unpack m.stage = assemble m.code := unpack_bytes ok.words
  refine ⟨pack_bytes ok.words, ?_, read, by rw [read, decode_assemble]⟩
  rw [Module.stage, bytes_length, assemble_length]; omega

/-- Frame selected by `scripts/check-linux-seed.py`: ID, **word** count,
the records, then a zero ID, resource byte count and one word per character. -/
def inputs (ms : List Module) := ms.flatMap fun m => m.slot :: (4*m.code.length) :: assemble m.code

def Bundle.frame (b : Bundle) := inputs b.modules ++ 0 :: b.resources.length :: b.resources

def inputOffset (pre : List Module) := 2*pre.length + 4*records pre

theorem inputs_length (ms) : (inputs ms).length = inputOffset ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [inputs, List.flatMap_cons, List.cons_append, List.length_cons, List.length_append,
      inputOffset, records, assemble_length] at ih ⊢
    omega

theorem frame_length (b : Bundle) : b.frame.length = b.inputWords := by
  rw [Bundle.frame, List.length_append, inputs_length, List.length_cons, List.length_cons]
  unfold Bundle.inputWords inputOffset; omega

theorem frame_bounded {b} (ok : Bundle.Valid b) : ∀ w ∈ b.frame, w < 2^64 := by
  rw [Bundle.frame, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_cons]
  refine ⟨?_, by decide, by have := ok.count; omega, fun w hw => by have := ok.ascii w hw; omega⟩
  intro w hw
  obtain ⟨m, hm, hw⟩ := List.mem_flatMap.mp hw
  have good := ok.modules m hm
  obtain ⟨pre,post,order⟩ := List.append_of_mem hm
  have := ok.space
  rw [Bundle.inputWords, order, records_append, records] at this
  rw [List.mem_cons, List.mem_cons] at hw
  rcases hw with rfl | rfl | mem
  · have := good.2.1; omega
  · omega
  · exact good.words w mem

/-- Reconstruct the wire frame from just the ELF, independently of source
inputs. Noncanonical or malformed files have no frame. -/
def recoverFrame (bs : Bytes) : Option Bytes := (decode bs).map fun b => bytes b.frame

theorem recoverFrame_exact {bs raw} : recoverFrame bs = some raw ↔
    ∃ b : Bundle, b.Valid ∧ bs = serialize b ∧ HostPacking.pack 8 b.frame = some raw := by
  simp only [recoverFrame, Option.map_eq_some_iff, decode_exact]
  constructor
  · rintro ⟨b,⟨valid,file⟩,rfl⟩
    exact ⟨b,valid,file,pack_bytes (frame_bounded valid)⟩
  · rintro ⟨b,valid,file,pack⟩
    exact ⟨b,⟨valid,file⟩,Option.some.inj ((pack_bytes (frame_bounded valid)).symm.trans pack)⟩

/-- The input frame and ELF cover the same complete stage, at the exact
respective displacements. Each module consumes one RET after its last slot. -/
structure Embedded (bs : Bytes) (b : Bundle) (pre : List Module) (m : Module) : Prop where
  valid : m.Valid
  address : LinuxSeed.address bs m.slot = some (imageBase + offset pre)
  direct : extract bs m.slot = some m.code
  start : 2560 ≤ offset pre ∧ offset pre % 8 = 0
  stop : offset pre + m.size ≤ offset b.modules ∧ offset b.modules ≤ bs.length
  block : slice bs (offset pre) m.size = bytes (emitCode m.host (offset pre) m.code ++ [195])
  input : 0 < 4*m.code.length ∧ inputOffset pre + 2 + 4*m.code.length + 2 ≤ b.inputWords ∧
    b.inputWords ≤ 524288
  stage : slice (bytes b.frame) (8*(inputOffset pre+2)) (32*m.code.length) = m.stage

theorem embedded {bs b pre m post} (ok : decode bs = some b)
    (order : b.modules = pre ++ m :: post) : Embedded bs b pre m := by
  obtain ⟨valid, wire⟩ := decode_exact.mp ok
  have mem : m ∈ b.modules := by simp [order]
  have good := valid.modules m mem
  refine ⟨good, address_boundary ok order, (extract_exact ok).mpr mem, ?_, ?_, ?_, ?_, ?_⟩
  · unfold offset span; omega
  · rw [(sections ok).file, Bundle.size]
    simp only [order, offset, span_append, span_cons]; omega
  · let head := preamble b.size (imageBase + offset b.modules) b.resources.length ++ table b.modules
    apply slice_bytes (l := head ++ emitModules 2560 pre)
      (r := emitModules (offset pre + m.size) post ++ b.resources)
    · simp only [wire, serialize, layout, order, head, emitModules_append, emitModules,
        offset, List.append_assoc, List.nil_append, List.cons_append]
    · simp only [head, List.length_append, preamble_length, table_length, offset]
      have := emitModules_length 2560 pre; omega
    · simp [emitCode_length, Module.size]; omega
  · refine ⟨by have := good.2.2.1; omega, ?_, valid.space⟩
    simp only [Bundle.inputWords, inputOffset, order, records_append, records,
      List.length_append, List.length_cons]; omega
  · apply slice_bytes (l := inputs pre ++ [m.slot, 4*m.code.length])
      (r := inputs post ++ 0 :: b.resources.length :: b.resources)
    · simp only [Bundle.frame, order, inputs, List.flatMap_append, List.flatMap_cons,
        List.append_assoc, List.cons_append, List.nil_append]
    · simp [inputs_length]
    · rw [assemble_length]; omega

/-- Exact slot bytes, including all padding and relative patches. -/
theorem Embedded.instruction {bs b pre m} (e : Embedded bs b pre m) (k : Nat)
    (hk : k < m.code.length) :
    let ip := offset pre + 40*k
    supported m.code[k] = true ∧ inRange k m.code.length m.code[k] = true ∧
    2560 ≤ ip ∧ ip+40 ≤ offset pre + m.size ∧
    slice bs ip 40 = bytes (slot m.host ip m.code[k]).words := by
  obtain ⟨reg,target⟩ := checkCode_at e.valid.2.2.2 k hk
  rw [Nat.zero_add] at target
  have bound : 40*k+40 ≤ m.size := by unfold Module.size; omega
  refine ⟨reg,target,by have := e.start.1; omega,by omega,?_⟩
  rw [← slice_slice _ _ _ _ _ bound, e.block]
  obtain ⟨l,r,body,len⟩ := emitCode_at m.host (offset pre) m.code k hk
  apply slice_bytes (l := l) (r := r ++ [195])
  · rw [body, List.append_assoc (l ++ _)]
  · omega
  · rfl

theorem Embedded.ret {bs b pre m} (e : Embedded bs b pre m) :
    slice bs (offset pre + 40*m.code.length) 8 = [195,0,0,0,0,0,0,0] := by
  rw [← slice_slice _ _ m.size _ _ (by unfold Module.size; omega), e.block]
  change _ = bytes [195]
  apply slice_bytes (l := emitCode m.host (offset pre) m.code) (r := [])
  · rw [List.append_nil]
  · rw [emitCode_length]; omega
  · rfl

end FormLang.Stage2.LinuxSeed
