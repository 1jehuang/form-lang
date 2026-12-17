import FormLang.Stage2.NativeLiveMapping

/-! S-mode instruction fetch for the scalar boot image (privileged ISA v1.12,
Sv39). The platform preconditions are the `NativeBootStub.reset` convention,
implemented boot CSRs and PMP granting page-table reads and code execution
under the written NAPOT configuration. The payload window has stable privilege
and translation CSRs, coherent instruction and page-table reads (no stale
I-cache or TLB entries), sequential byte RAM, no interfering writers, and no
asynchronous traps or hardware errors. In particular, writing SATP alone is
not a proof of coherence. Neither a clock nor a device is modeled here. -/
namespace FormLang.Stage2.NativeFetch
open Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun NativeBootStub

/-- Restricted Sv39 walk for low canonical S-mode instruction addresses. Read
an actual 64-bit root entry. Require a level-2 leaf, the emitted V/R/W/X/A/D
flags (U clear), no high extensions or reserved bits, and gigapage alignment.
`none` means unsupported by this model, not necessarily a hardware fault. -/
def translate (t : State) (m : Bytes) (va : Nat) : Option Nat :=
  if t.supervisor = true ∧ t.csr CSR_SATP / 2^60 = 8 ∧
      t.csr CSR_PMPADDR0 = 0x3fffffffffffff ∧ t.csr CSR_PMPCFG0 = 0x1f ∧ va < 2^38 then do
    let vpn := va / 0x40000000 % 512
    let pte ← NativeLive.entry m (NativeLive.root (t.csr CSR_SATP)) vpn
    let frame := NativeLive.frame pte
    if pte % 1024 = 0xcf ∧ frame % 0x40000000 = 0 then
      some (frame + va % 0x40000000)
    else none
  else none

/-- Translate each byte independently before assembling a little-endian word.
No instruction list, ELF parser or static page-table array is consulted. -/
def read (t : State) (m : Bytes) (va : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let p ← translate t m va
    let tail ← read t m (va+1) n
    return (m p).toNat + 256*tail

/-- Like `RamRun`, use an instruction index relative to the boot entry PC.
Reject negative indices rather than aliasing them to the first instruction. -/
def word (t : State) (m : Bytes) (pc : Int) : Option Nat :=
  let va := t.pc + 4*pc.toNat
  if 0 ≤ pc ∧ va % 4 = 0 then read t m va 4 else none

def fetch (t : State) (m : Bytes) (pc : Int) : Option RInstr :=
  (word t m pc).bind NativeDecode.decode

/-- The installed PTE, not an assumed physical address, determines the result. -/
theorem identity {s t file m va} (ready : NativeBootStub.Ready s t) (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (lo : RAM ≤ va) (hi : va < RAM + 0x40000000) : translate t m va = some va := by
  unfold RAM at lo hi
  have vpn : va / 0x40000000 % 512 = 2 := by omega
  have code : NativeLive.entry m ROOT 2 = some (pteLeafRWX RAM) := by
    rw [NativeLive.entry, NativeLive.code_pte image tables]; decide
  have valid : pteLeafRWX RAM % 1024 = 0xcf ∧
      NativeLive.frame (pteLeafRWX RAM) % 0x40000000 = 0 := by decide
  unfold translate
  rw [ite_eq_left ⟨ready.supervisor, NativeLive.boot_mode ready, ready.pmpAddr, ready.pmpCfg,
    by omega⟩]
  simp only [vpn, NativeLive.boot_root ready, code, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left valid, show NativeLive.frame (pteLeafRWX RAM) = RAM by decide]
  unfold RAM
  exact congrArg some (by omega)

private theorem read_identity {t m va n}
    (walk : ∀ d < n, translate t m (va+d) = some (va+d)) :
    read t m va n = some (readLE m va n) := by
  induction n generalizing va with
  | zero => rfl
  | succ n ih =>
    have head : translate t m va = some va := walk 0 (by omega)
    have tail : read t m (va+1) n = some (readLE m (va+1) n) := by
      apply ih
      intro d hd
      rw [Nat.add_assoc]
      exact walk _ (by omega)
    rw [read, head, tail, readLE]
    rfl

private theorem digit_read {m : Bytes} {p n d : Nat} (lt : d < n) :
    digit (readLE m p n) d = m (p+d) := by
  induction n generalizing p d with
  | zero => omega
  | succ n ih =>
    have small := (m p).toNat_lt
    cases d with
    | zero =>
      apply UInt8.toNat_inj.mp
      rw [Nat.add_zero p, digit, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', readLE]
      omega
    | succ d =>
      rw [show p+(d+1) = p+1+d by omega, ← ih (p := p+1) (d := d) (by omega)]
      unfold digit
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, readLE,
        show ((m p).toNat + 256 * readLE m (p+1) n) / 256 = readLE m (p+1) n by omega]

/-- `NativeDecode.decode` checks re-encoding. Thus every accepted image word
can be decoded again from the encoding of its decoded instruction. -/
private theorem decodable {ws : List Nat} {P : List RInstr}
    (dec : ws.mapM NativeDecode.decode = some P) :
    ∀ i ∈ P, NativeDecode.decode i.encode = some i := by
  induction ws generalizing P with
  | nil => cases dec; simp
  | cons w ws ih =>
    rw [List.mapM_cons] at dec
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at dec
    obtain ⟨i, first, P, rest, rfl⟩ := dec
    have eq : i.encode = w := by
      dsimp only [NativeDecode.decode] at first
      split at first
      · rename_i enc; cases first; exact enc
      · cases first
    exact List.forall_mem_cons.mpr ⟨by rw [eq]; exact first, ih rest⟩

/-- The complete fetch footprint, including the last byte of an ECALL. -/
structure Fetched (t : State) (m : Bytes) (pc : Int) (i : RInstr) : Prop where
  nonnegative : 0 ≤ pc
  entry : t.pc = PAYLOAD
  aligned : (t.pc + 4*pc.toNat) % 4 = 0
  below : t.pc + 4*pc.toNat + 4 ≤ DIGITS
  walk : ∀ d < 4, translate t m (t.pc + 4*pc.toNat + d) = some (t.pc + 4*pc.toNat + d)
  physical : readLE m (t.pc + 4*pc.toNat) 4 = i.encode
  encoded : word t m pc = some i.encode
  decoded : fetch t m pc = some i

theorem Fetched.byte {t m pc i} (h : Fetched t m pc i) {d : Nat} (lt : d < 4) :
    m (t.pc + 4*pc.toNat + d) = digit i.encode d := by
  rw [← h.physical, digit_read lt]

/-- Recover the instruction from the installed segment, without assuming that
fetch, translation, or decoding of the RAM word succeeds. -/
theorem fetched {s t file m P pc i} (ready : NativeBootStub.Ready s t) (image : Resident file m)
    (fit : Fits file) (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (dec : decodePayload file = some P) (hit : fetchR P pc = some i) : Fetched t m pc i := by
  obtain ⟨below, physical⟩ := image.payload_word fit dec hit
  rw [← ready.pc] at below physical
  have pos : 0 ≤ pc := by
    unfold fetchR at hit
    split at hit
    · assumption
    · cases hit
  have aligned : (t.pc + 4*pc.toNat) % 4 = 0 := by rw [ready.pc]; unfold PAYLOAD RAM; omega
  have walk : ∀ d < 4, translate t m (t.pc + 4*pc.toNat + d) = some (t.pc + 4*pc.toNat + d) := by
    intro d lt
    apply identity ready image tables
    · rw [ready.pc]; unfold PAYLOAD; omega
    · unfold DIGITS at below; omega
  have encoded : word t m pc = some i.encode := by
    dsimp only [word]
    rw [ite_eq_left ⟨pos, aligned⟩, read_identity walk, physical]
  refine ⟨pos, ready.pc, aligned, below, walk, physical, encoded, ?_⟩
  obtain ⟨_, _, all⟩ := Option.bind_eq_some_iff.mp dec
  rw [fetchR, ite_eq_left pos] at hit
  rw [fetch, encoded, Option.bind_some]
  exact decodable all _ (List.mem_of_getElem? hit)

/-- The same live root and instruction bytes survive *any* RAM prefix,
including loops and stores. No invariant on the word shadow is required. -/
theorem after_prefix {s t file m P pc u q v b n i} (ready : NativeBootStub.Ready s t)
    (image : Resident file m) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (dec : decodePayload file = some P) (path : RamRun P pc u m q v b n)
    (hit : fetchR P q = some i) : Fetched t b q i :=
  fetched ready (image.payload fit path) fit tables dec hit

/-- A terminal ECALL is fetched at its own PC, not counted as retired. -/
theorem after_halt {s t file m u q v b n} (ready : NativeBootStub.Ready s t) (image : Resident file m)
    (fit : Fits file) (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (halt : RamHalt file u m q v b n) : Fetched t b q .ecall := by
  obtain ⟨_, dec, path, stop⟩ := halt
  exact after_prefix ready image fit tables dec path stop

end FormLang.Stage2.NativeFetch
