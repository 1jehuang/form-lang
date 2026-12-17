import FormLang.Stage2.ProofVector

/-!
# The installed RV64V image, before the first application instruction

Recover the common monitor, stub and page tables from the loader's segment,
not from a second ELF assembled with the patched words. Both the stub and
mixed payload below can be read from the same physical byte map. The scalar
payload decoder is deliberately not used for the mixed instructions.
-/
namespace FormLang.Stage2.ProofVector.Boot
open Backend.Rv64 NativeBootstrap NativeTrapRun NativePhysical
open Simd.VectorMixed (unpack)

variable {file : Artifact.Bytes} {ram : NativePhysical.Bytes}

/-- The single PT_LOAD starts at the reset PC. The size bound protects the
monitor scratch and the entire data window, including for mixed payloads. -/
structure Image (file : Artifact.Bytes) : Prop where
  loaded : NativeLoader.load file = some ⟨RAM, RAM, file.drop 4096⟩
  fits : Fits file
  bootRead : bootWords file = some (boot (RAM + 0x800))
  handlerRead : handlerWords file = some handler
  tablesRead : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0])

private theorem canonical {img : NativeLoader.Loaded}
    (h : NativeLoader.load file = some img) :
    NativeLoader.load file = some ⟨RAM, RAM, file.drop 4096⟩ := by
  unfold NativeLoader.load at *
  dsimp only at *
  split at h <;> first | contradiction | exact ite_eq_left (by assumption)

private theorem slice {a b : Artifact.Bytes} (same : a.take 0x4000 = b.take 0x4000)
    (off n : Nat) (room : off + n ≤ 0x4000) :
    (a.drop off).take n = (b.drop off).take n := by
  have h := congrArg (List.take n) (congrArg (List.drop off) same)
  rw [List.drop_take, List.drop_take, List.take_take, List.take_take,
    Nat.min_eq_left (by omega)] at h
  exact h

/-- The reservation's compiled image supplies only the fixed pages and a
size bound. The loader checks the *new* file, including its size fields. -/
theorem image {m ws n body} {xs : List RInstr}
    (commit : Commit m n (compilerImage xs).data.toList) (size : xs.length * 4 ≤ 0xec000)
    (reload : Reloaded m ws n body file) : Image file := by
  obtain ⟨a,b,old,new,_,_,pre⟩ := reload.loaded
  rw [commit.valid.2.2.2] at old
  have len := reload.length.trans (congrArg List.length commit.valid.2.2.2)
  have stub := reload_boot xs size
  have monitor := reload_handler xs size
  have tables := reload_tables xs size
  obtain ⟨_,_,_,bootRoom,handlerRoom,_⟩ := addresses
  have bootBound := Nat.le_of_add_le_add_left bootRoom
  have handlerBound : 0x800 + 4 * handler.length ≤ 0x1000 :=
    Nat.le_of_add_le_add_left (Nat.le_trans
      (Nat.le_of_eq (Nat.add_assoc RAM 0x800 (4 * handler.length)).symm) handlerRoom)
  refine ⟨canonical new, ?_, ?_, ?_, ?_⟩
  · have bound := image_fits size
    rw [Fits,List.length_drop] at bound
    rw [Fits,List.length_drop,len]
    exact bound
  · have same := slice pre 0 (4 * (boot (RAM + 0x800)).length)
      (by rw [Nat.zero_add]; exact Nat.le_trans bootBound (by decide))
    rw [List.drop_zero,List.drop_zero] at same
    simpa only [bootWords,old,new,Option.map_some,Option.bind_some,same] using stub
  · have same := slice pre 0x800 (4 * handler.length) (Nat.le_trans handlerBound (by decide))
    simpa only [handlerWords,old,new,Option.map_some,Option.bind_some,same] using monitor
  · have same := slice pre 0x1000 0x3000 (by decide)
    simpa only [tableWords,old,new,Option.map_some,Option.bind_some,same] using tables

/-- Aligned little-endian physical instruction words, not a decode oracle. -/
def wordsAt (ram : NativePhysical.Bytes) (base count : Nat) :=
  (List.range count).map fun i => readLE ram (base + 4*i) 4

def stub (ram : NativePhysical.Bytes) := wordsAt ram RAM (boot (RAM + 0x800)).length

def code (file : Artifact.Bytes) (ram : NativePhysical.Bytes) :=
  wordsAt ram PAYLOAD ((file.drop 0x5000).length / 4)

theorem Image.stub_eq (img : Image file) (resident : Resident file ram) :
    stub ram = boot (RAM + 0x800) := by
  apply List.ext_getElem
  · rw [stub,wordsAt,List.length_map,List.length_range]
  intro i _ hi
  simp only [stub,wordsAt,List.getElem_map,List.getElem_range]
  exact resident.boot_word img.bootRead (List.getElem?_eq_getElem hi)

private theorem digits {bs : Artifact.Bytes} {base n : Nat}
    (here : ∀ i x, bs[i]? = some x → ram (base+i) = x) (len : n ≤ bs.length) :
    readLE ram base n = HostPacking.value (bs.take n) := by
  induction n generalizing bs base with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => cases len
    | cons x xs =>
      have first : ram base = x := here 0 x rfl
      rw [readLE,first,List.take_succ_cons,HostPacking.value]
      rw [ih _ (Nat.le_of_succ_le_succ len)]
      intro i y get
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact here (i+1) y get

private theorem wordsAt_unpack {bs : Artifact.Bytes} {base n : Nat}
    (here : ∀ i x, bs[i]? = some x → ram (base+i) = x) (len : 4*n ≤ bs.length) :
    wordsAt ram base n = HostPacking.unpack 4 bs n := by
  induction n generalizing bs base with
  | zero => rfl
  | succ n ih =>
    have tail : ∀ i x, (bs.drop 4)[i]? = some x → ram (base+4+i) = x := by
      intro i x hit
      rw [List.getElem?_drop] at hit
      rw [Nat.add_assoc]
      exact here _ _ hit
    rw [HostPacking.unpack, ← digits here (by omega : 4 ≤ bs.length),
      ← ih tail (by rw [List.length_drop]; omega), wordsAt, wordsAt,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.mul_succ, Nat.mul_zero, Nat.add_zero,
      Nat.add_assoc, Nat.add_comm 4]

/-- All mixed machine instruction fetches, including the appended ECALL,
are from the installed physical bytes at PAYLOAD, with no scalar tail. -/
theorem code_eq (resident : Resident file ram) :
    code file ram = unpack 4 (file.drop 0x5000) := by
  refine wordsAt_unpack (base := PAYLOAD) (bs := file.drop 0x5000) ?_ (Nat.mul_div_le ..)
  intro i x hit
  refine (congrArg ram (Nat.add_assoc RAM 0x4000 i)).trans (resident (0x4000+i) x ?_)
  rw [List.getElem?_drop] at hit
  rw [List.getElem?_drop, ← Nat.add_assoc 4096 0x4000 i]
  exact hit

theorem Image.instruction (img : Image file) {i w : Nat}
    (hit : (code file ram)[i]? = some w) :
    PAYLOAD + 4*i + 4 ≤ DIGITS ∧ readLE ram (PAYLOAD + 4*i) 4 = w := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  constructor
  · rw [code,wordsAt,List.length_map,List.length_range,List.length_drop] at lt
    have room := img.fits
    rw [Fits,List.length_drop] at room
    unfold PAYLOAD
    omega
  · simp only [code,wordsAt,List.getElem_map,List.getElem_range]

end FormLang.Stage2.ProofVector.Boot
