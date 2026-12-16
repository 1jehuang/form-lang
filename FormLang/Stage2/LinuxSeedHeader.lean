import FormLang.Stage2.LinuxPortBytes
import FormLang.Stage2.HostPacking

/-! Exact static Linux ELF64 prefix, including zero padding. The fixed
stores are pinned to the checked-in `bootstrap/linux.form`, independently
of any seed, digest, loader, or claim about running the source program.
All offsets below are bytes unless a word index is explicitly indicated. -/
namespace FormLang.Stage2.LinuxSeed
open Artifact (Bytes)

/-- Same little-endian 8-byte words as host command 5 and `LinuxPort`. -/
def bytes (ws : List Nat) : Bytes := ws.flatMap (Backend.X64.le · 8)

theorem bytes_length (ws : List Nat) : (bytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [bytes, List.flatMap_cons, List.length_append, Backend.X64.le_len]
    rw [bytes] at ih
    rw [ih, List.length_cons]; omega

theorem bytes_append (l r) : bytes (l ++ r) = bytes l ++ bytes r := List.flatMap_append

theorem pack_bytes {ws} (h : ∀ w ∈ ws, w < 2^64) : HostPacking.pack 8 ws = some (bytes ws) :=
  HostPacking.pack_exact.mpr ⟨by decide, h, rfl⟩

-- Avoid recursion depth proportional to the file size on the Lean interpreter.
private def unpackAux : Nat → Bytes → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | n+1, bs, acc => unpackAux n (bs.drop 8) (HostPacking.value (bs.take 8) :: acc)

/-- The candidate reader ignores a partial last word. Decoding will reject
it by exact byte comparison, even if the extra bytes are all zero. -/
def unpack (bs : Bytes) := unpackAux (bs.length / 8) bs []

theorem unpack_eq (bs : Bytes) : unpack bs = HostPacking.unpack 8 bs (bs.length / 8) := by
  have aux (n : Nat) (xs : Bytes) (acc : List Nat) :
      unpackAux n xs acc = acc.reverse ++ HostPacking.unpack 8 xs n := by
    induction n generalizing xs acc with
    | zero => simp [unpackAux, HostPacking.unpack]
    | succ n ih => simp [unpackAux, HostPacking.unpack, ih]
  exact aux _ bs []

theorem unpack_bytes {ws} (h : ∀ w ∈ ws, w < 2^64) : unpack (bytes ws) = ws := by
  rw [unpack_eq, bytes_length, Nat.mul_div_cancel_left _ (by decide)]
  exact HostPacking.unpack_pack (pack_bytes h)

def slice (bs : Bytes) (off len : Nat) : Bytes := (bs.drop off).take len

theorem slice_bytes {bs l m r off len} (wire : bs = bytes (l ++ m ++ r))
    (start : 8 * l.length = off) (size : 8 * m.length = len) :
    slice bs off len = bytes m := by
  rw [wire, List.append_assoc, bytes_append, bytes_append, slice,
    List.drop_left' ((bytes_length l).trans start), List.take_left' ((bytes_length m).trans size)]

theorem slice_slice (bs off len i n) (fits : i+n ≤ len) :
    slice (slice bs off len) i n = slice bs (off+i) n := by
  simp only [slice, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega : n ≤ len-i)]

def imageBase : Nat := 0x400000
def hostBase : Nat := 0x10000000
def guestBase : Nat := 0x18000000
def hostWords : Nat := 0x2000000
def guestWords : Nat := 0x1000000

/-- 64-byte ELF header, three 56-byte program headers (RX file, RW BSS,
RW GNU_STACK), then 24 bytes of zero-fill before `_start` at 0x400100. -/
def header (size : Nat) : List Nat :=
  [282584257676671, 0, 4299030530, imageBase+256, 64, 0, 15762873573703680, 3,
   21474836481, 0, imageBase, imageBase, size, size, 4096,
   25769803777, 0, hostBase, hostBase, 0, 8*hostWords, 4096,
   27455186257, 0, 0, 0, 0, 0, 16, 0, 0, 0]

/-- Words 32..109. Include the launcher, dispatcher, pack/unpack, log,
reset, syscall, invoke, resources and envp setup, including partial words. -/
def launcher : List Nat :=
  [14360026479033630529, 1099511758983, 5476940096848412928, 8584134132519666827,
   109951957472988492, 2698995628059537664, 5315090923639835464, 219903397180411017,
   18394960057003045632, 9638265942148991430, 139586123250300352, 16717361817180569600,
   53914831840870796, 35394404227219458, 1080863911587610624, 724741] ++
  LinuxPort.dispatchWords ++
  [16193756199172867020, 36226207809798455, 150132918583296, 286686079783487488,
   4128674958401111567, 11345682612235695095, 8642470683756236104, 17309950265864833172,
   5298053889580108663, 5545959247566552205, 9603926205377053579, 8361205950968132809,
   5272716828442052941, 18446564325285034115, 12486250256427287551, 9731997319787658568,
   14118752580897079113, 12342333578536203791, 1185580274927531746, 1090127026669202760,
   14119315895922665605, 5256760676678584493, 144116259691742117, 5548434736869216000,
   18446742997871621689, 1148480903794953544, 3786764225548843143, 5246457484008835319,
   16414083320654199945, 10178693583778695196, 484775261962104, 1139473687210033152,
   15276571675366180997, 53506633854140355, 20300955648, 5189570638288788664,
   18446742585588301957] ++
  LinuxPort.systemWords ++
  [18335147007523062600, 576695070876041215, 7098816348151087168, 6215344898875326462,
   53833242277902979, 817135878144, 931680831489, 16683945872335867208,
   17509995351681646641, 15619751557422099272, 6728168241388060672, 4612812078129563843,
   4612820873551497216, 5256562939543994112, 9892465287738772133, 214404767549575]

/-- Lines 19..126 apart from comments and blank rows. Header words 12
and 13 are initially clear, then patched at `sealed:`. -/
def fixedStores :=
  (((LinuxPort.stores 0 (header 0)).zip (header 0)).filter (·.2 != 0)).map Prod.fst ++
    LinuxPort.stores 32 launcher

-- One finite kernel comparison for all 95 indexed decimal stores. Splitting
-- the source by code path repeats the string traversal and costs more.
set_option maxRecDepth 30000 in
theorem source_stores :
    (LinuxPort.lines LinuxPort.source 19 108).filter (· != []) = fixedStores := by
  unfold LinuxPort.lines LinuxPort.source
  rw [String.toList_ofList]
  decide +kernel

theorem header_length (size : Nat) : (header size).length = 32 := rfl
theorem launcher_length : launcher.length = 78 := rfl

private theorem launcher_bounded : ∀ w ∈ launcher, w < 2^64 := by
  have ok : launcher.all (· < 2^64) = true := by decide +kernel
  simpa [List.all_eq_true] using ok

/-- First 256 words. The resource descriptor is at byte offsets 0x400 and
0x408, and the 64-word entry table starts immediately after this prefix. -/
def preamble (size ptr count : Nat) : List Nat :=
  header size ++ launcher ++ List.replicate 18 0 ++ [ptr,count] ++ List.replicate 126 0

theorem preamble_length (size ptr count) : (preamble size ptr count).length = 256 := by
  simp [preamble, header_length, launcher_length]

theorem preamble_bounded {size ptr count} (hs : size < 2^64) (hp : ptr < 2^64)
    (hc : count < 2^64) : ∀ w ∈ preamble size ptr count, w < 2^64 := by
  have h : ∀ w ∈ header size, w < 2^64 := by simp [header, imageBase, hostBase, hostWords, hs]
  simp only [preamble, List.forall_mem_append]
  exact ⟨⟨⟨⟨h, launcher_bounded⟩, by simp⟩, by simp [hp, hc]⟩, by simp⟩

theorem preamble_ptr (size ptr count) : (preamble size ptr count)[128]? = some ptr := rfl

/-- Port opcodes are read from the file, not supplied as a premise. -/
def portImage (bs : Bytes) : Option LinuxPort.Code := do
  let dispatch ← LinuxPort.block 28 0x180 ((slice bs 0x180 28).map UInt8.toNat)
  let system ← LinuxPort.block 39 0x2c9 ((slice bs 0x2c9 39).map UInt8.toNat)
  return dispatch ++ system

private theorem launcher_port :
    (slice (bytes launcher) 128 28).map UInt8.toNat =
      (LinuxPort.bytes LinuxPort.dispatchWords).take 28 ∧
    (slice (bytes launcher) 457 39).map UInt8.toNat =
      (LinuxPort.bytes LinuxPort.systemWords).drop 1 := by decide +kernel

theorem port_decodes {bs} (launch : slice bs 0x100 624 = bytes launcher) :
    portImage bs = some LinuxPort.code := by
  have pin := launcher_port
  rw [← launch, slice_slice _ _ _ _ _ (by decide), slice_slice _ _ _ _ _ (by decide)] at pin
  unfold portImage
  rw [show 0x180 = 0x100 + 128 by decide, show 0x2c9 = 0x100 + 457 by decide, pin.1, pin.2]
  exact LinuxPort.image_decodes

/-- The trusted host can address the whole RW mapping. Guest RAM is the
upper half only. All widened resources fit strictly below guest RAM. -/
theorem arena_offsets {size count : Nat} (cap : size ≤ 6400000) (res : count ≤ 32768) :
    imageBase + size < hostBase ∧ imageBase + 8*256 = 0x400800 ∧
    hostBase + 8*300000 = 0x10249f00 ∧ hostBase + 8*(300000+count) ≤ guestBase ∧
    hostBase + 8*9980 = 0x100137e0 ∧ guestBase = hostBase + 8*guestWords ∧
    guestBase + 8*guestWords = hostBase + 8*hostWords ∧ hostBase + 8*hostWords < 2^32 := by
  unfold imageBase hostBase guestBase hostWords guestWords
  omega

end FormLang.Stage2.LinuxSeed
