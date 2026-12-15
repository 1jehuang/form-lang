import FormLang.Architecture.ServiceResidentWitnessImage
import FormLang.Architecture.ServicePilotSerial

/-!
# Inlined COM1 polling loops in the resident

Offsets in this file are relative to the loaded controller at 0x11e000,
file offset 0x18000. Check the finite loop template at the listed sites,
including the branch displacements. Intel SDM 325462 rev. 084 Vol. 2,
IN/OUT, TEST, SUB, Jcc, JMP and MOV. Project only the port decisions,
assuming successful fetch, I/O and memory operations, the indicated entry
and, where used, live EBX = 0x3fd and R12D = 0x3f8 from the checked MOVs.
In particular this is not a claim that the C controller reaches each site,
that the source/destination addresses are correct, or about UART latency.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Traffic
open ServicePilotSerial (transfer)

abbrev Reader := Nat → Nat → Nat

def read (b : ByteArray) : Reader := fun i n => Sys.KBootPages.le b (0x18000+i) n

def rel8 (u : Reader) (pc : Nat) :=
  let d := u (pc+1) 1
  if d < 128 then pc+2+d else pc+2+d-256

def rel32 (u : Reader) (pc : Nat) :=
  let d := u (pc+1) 4
  if d < 2^31 then pc+5+d else pc+5+d-2^32

/-- Offsets of MOV count, TEST ready, SUB, MOV DX, IN status, transfer
label, MOV DX, data port operation, and failure exit. Mask intake and the
out-of-line `read_bytes` reader have a distinct, idle-capable template. -/
structure Site where
  init : Nat
  test : Nat
  down : Nat
  poll : Nat
  sample : Nat
  move : Nat
  dx : Nat
  io : Nat
  fail : Nat
  tx : Bool

def headerSites : List Site := [
  -- FORM16, nonce, enabled, epoch, READY, fuel, nonce echo
  ⟨0x1e2,0x1f0,0x1f4,0x1f9,0x1fe,0x206,0x20a,0x213,0x203,true⟩,
  ⟨0x222,0x230,0x234,0x239,0x23e,0x245,0x249,0x24e,0x203,false⟩,
  ⟨0x271,0x280,0x284,0x289,0x28e,0x29f,0x2a3,0x2a8,0x293,false⟩,
  ⟨0x2d8,0x2e0,0x2e4,0x2e9,0x2ee,0x345,0x349,0x34e,0x2f3,false⟩,
  ⟨0x321,0x330,0x334,0x339,0x33e,0x391,0x395,0x39f,0x2f3,true⟩,
  ⟨0x363,0x370,0x374,0x37d,0x382,0x2fa,0x2fe,0x303,0x2f3,false⟩,
  ⟨0x3b3,0x3c0,0x3c4,0x3cd,0x3d2,0x3dc,0x3e0,0x3ea,0x2f3,true⟩,
  -- outer length low, high, packet body
  ⟨0x4de,0x4e8,0x4f0,0x4f9,0x4fb,0x784,0x784,0x787,0x450,false⟩,
  ⟨0x788,0x798,0x79c,0x7a5,0x7a7,0x7b1,0x7b1,0x7b4,0x450,false⟩,
  ⟨0x7dd,0x7e8,0x7f0,0x7f9,0x7fb,0x505,0x509,0x50c,0x450,false⟩]

def publicationSites : List Site := [
  -- receipt nonce, sequence, owner, tag, value, post-epoch
  ⟨0x84d,0x858,0x85c,0x865,0x867,0x871,0x875,0x87c,0x77c,true⟩,
  ⟨0x88b,0x898,0x89c,0x8a5,0x8a7,0x8b1,0x8b5,0x8bc,0x77c,true⟩,
  ⟨0x8c6,0x8d0,0x8d4,0x8dd,0x8df,0x8e9,0x8eb,0x8ee,0x77c,true⟩,
  ⟨0x8ef,0x900,0x904,0x90d,0x90f,0x919,0x91b,0x91e,0x77c,true⟩,
  ⟨0x91f,0x930,0x934,0x93d,0x93f,0x949,0x94c,0x94f,0x77c,true⟩,
  ⟨0x965,0x970,0x974,0x97d,0x97f,0x9bf,0x9c3,0x9ca,0x77c,true⟩,
  -- DONE, post-fuel, ACK nonce, NEXT, DONE sequence, NEXT sequence
  ⟨0x98e,0x998,0x9a0,0x9a9,0x9ae,0xb64,0xb68,0xb71,0x450,true⟩,
  ⟨0x9de,0x9e8,0x9ec,0x9f5,0x9f7,0xa20,0xa24,0xa2b,0x77c,true⟩,
  ⟨0xa3b,0xa42,0xa46,0xa4f,0xa54,0xa82,0xa86,0xa8b,0x77c,false⟩,
  ⟨0xb2b,0xb38,0xb3c,0xb45,0xb47,0xbac,0xbb0,0xbb7,0x450,true⟩,
  ⟨0xb84,0xb90,0xb94,0xb9d,0xba2,0xbf4,0xbf8,0xc01,0x450,true⟩,
  ⟨0xbca,0xbd8,0xbdc,0xbe5,0xbea,0xc19,0xc1d,0xc26,0x450,true⟩]

def inlined := headerSites ++ publicationSites

/-- Both short and near encodings. `fall` immediately follows the Jcc. -/
private def branch (u : Reader) (pc op fall dest : Nat) :=
  if fall == pc+2 then u pc 1 == op && rel8 u pc == dest
  else fall == pc+6 && u pc 2 == 0x0f + 256*(op+0x10) && rel32 u (pc+1) == dest

private def errorPath (u : Reader) (pc dest : Nat) :=
  pc == dest || (u pc 1 == 0xeb && rel8 u pc == dest) ||
  (u pc 1 == 0xe9 && rel32 u pc == dest) ||
  -- One error branch duplicates the RBP restore instead of sharing it.
  (dest == 0x2f3 && pc == 0x387 && u pc 6 == 0xe960246c8b48 && rel32 u (pc+5) == 0x293 &&
    u dest 6 == 0xeb60246c8b48 && rel8 u (dest+5) == 0x293)

/-- Between the ready branch and the data IN/OUT there is no other branch.
The listed forms are pointer increments, byte sources and port setup. -/
private def dataPath (u : Reader) (p : Site) : Bool :=
  let before := p.dx-p.move
  let v := u p.move before
  let prep := before == 0 || (before == 2 && (v == 0xe889 || v == 0xf089)) ||
    (before == 3 && v == 0xc08944) || (before == 4 &&
      (v == 0x01c78348 || v == 0x01c68348 || v == 0x01c08349 || v == 0x01c38349))
  let direct := u p.dx 1 == 0xba
  let load := p.dx + (if direct then 5 else 3)
  let n := p.io-load
  let val := u load n
  p.move ≤ p.dx && prep &&
    (if direct then u (p.dx+1) 4 == 0x3f8 else u p.dx 3 == 0xe28944) &&
    load ≤ p.io && (n == 0 || (p.tx &&
      ((n == 4 && (val == 0xff47b60f || val == 0xff46b60f)) ||
        (n == 5 && val == 0xff40b60f41)))) && u p.io 1 == (if p.tx then 0xee else 0xec)

/-- The MOV and SUB name the same 32-bit counter. The only jump back to
TEST ready goes through the line-error test. The decrement reaches either
failure at zero or another status read. -/
def Site.code (p : Site) (u : Reader) : Bool :=
  let r := u p.init 1
  let start := p.init + (if p.init == 0x788 then 8 else 5)
  (r == 0xb9 || r == 0xbe || r == 0xbf) &&
  (p.init != 0x788 || u 0x78d 3 == 0xfe4788) &&
  u start 1 == 0xeb && rel8 u start == p.poll &&
  u p.test 1 == 0xa8 && branch u (p.test+2) 0x75 p.down p.move &&
  u p.down 2 == 0x83 + 256*(r+0x30) && branch u (p.down+3) 0x74 p.poll p.fail &&
  ((p.sample == p.poll+5 && u p.poll 5 == 0x3fdba) ||
   (p.sample == p.poll+2 && u p.poll 2 == 0xda89)) &&
  u p.sample 2 == 0xa8ec && branch u (p.sample+3) 0x74 (p.sample+5) p.test &&
  errorPath u (p.sample+5) p.fail && dataPath u p

structure Control where
  limit : Nat
  decrement : Nat
  error : UInt8
  ready : UInt8
  deriving DecidableEq

def uart (tx : Bool) : Control := ⟨1000000,1,0x1e,if tx then 0x20 else 1⟩

def Site.control (p : Site) (u : Reader) : Control :=
  ⟨u (p.init+1) 4, u (p.down+2) 1, UInt8.ofNat (u (p.sample+2) 1), UInt8.ofNat (u (p.test+1) 1)⟩

def verified (u : Reader) (p : Site) := p.code u && decide (p.control u = uart p.tx)

def loops (u : Reader) := u 0x403 5 == 0x3fdbb && u 0x40d 6 == 0x3f8bc41 &&
  inlined.all (verified u)

theorem header_sites : headerSites.all (verified (read resident)) := by
  unfold read
  simp only [residentView.le]
  decide +kernel

theorem publication_sites : publicationSites.all (verified (read resident)) := by
  unfold read
  simp only [residentView.le]
  decide +kernel

theorem resident_loops : loops (read resident) := by
  rw [loops, inlined, List.all_append, header_sites, publication_sites]
  simp only [read, residentView.le]
  decide +kernel

theorem inline_site {p : Site} (mem : p ∈ inlined) :
    p.code (read resident) ∧ p.control (read resident) = uart p.tx := by
  have sites := resident_loops
  simp only [loops, verified, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at sites
  exact sites.2 _ mem

/-- One unfolding of the common serial transfer with the masks and debit
actually recovered from this site's TEST and SUB instructions. -/
theorem inline_step {p : Site} (mem : p ∈ inlined) (s : Nat → UInt8) (i n : Nat) :
    let c := p.control (read resident)
    c.limit = 1000000 ∧ transfer s p.tx i (n+1) =
      if s i &&& c.error != 0 then (i+1,false)
      else if s i &&& c.ready != 0 then (i+1,true)
      else transfer s p.tx (i+1) (n+1-c.decrement) := by
  simp only [(inline_site mem).2, uart, Nat.add_sub_cancel]
  exact ⟨trivial, transfer.eq_2 _ _ _ _⟩

#print axioms resident_loops
#print axioms inline_step

end FormLang.Architecture.ServiceResidentWitnessElf.Traffic
