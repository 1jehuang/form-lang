import FormLang.Stage2.NativeTrapRunImage

/-! Physical page-table reads for the production scalar image. The loader's
readback is in 32-bit words. A walk instead reads an entire little-endian
64-bit PTE from the installed segment, including its upper half. -/
namespace FormLang.Stage2.NativeLive
open Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun

/-- Sv39 SATP.PPN, without the mode or ASID. -/
def root (satp : Nat) := satp % 2^44 * 4096

theorem boot_root {s t} (h : NativeBootStub.Ready s t) : root (t.csr CSR_SATP) = ROOT := by
  rw [h.satp]; decide

theorem boot_mode {s t} (h : NativeBootStub.Ready s t) : t.csr CSR_SATP / 2^60 = 8 := by
  rw [h.satp]; decide

/-- Track both root entries, the only possible non-leaf below the root,
and the invalid tail of L1 through the writer without evaluating it. -/
private def Layout (a : Array Nat) : Prop :=
  a.toList.length = 1536 ∧ ∀ i (hi : i < a.toList.length),
    let e := a.toList[i]
    (i = 1 → e = pteTable L1) ∧ (i = 2 → e = pteLeafRWX RAM) ∧
    (512 ≤ i → e % 1024 = 1 → e = pteTable L0) ∧ (576 ≤ i → i < 1024 → e = 0)

private theorem skeleton : Layout
    ((((Array.replicate 1536 0).set! 1 (pteTable L1)).set! 2 (pteLeafRWX RAM)).set! 512
      (pteTable L0)) := by
  constructor
  · simp only [Array.toList_set!, List.length_set, Array.toList_replicate, List.length_replicate]
  intro i hi
  simp only [Array.toList_set!, List.getElem_set, Array.toList_replicate, List.getElem_replicate]
  constructor
  · rintro rfl; rfl
  constructor
  · rintro rfl; rfl
  constructor
  · intro lo
    split
    · exact fun _ => rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  · intro lo _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem Layout.write {a : Array Nat} (h : Layout a) {i : Nat} (late : 2 < i)
    (used : i < 576 ∨ 1024 ≤ i) (pa : Nat) :
    Layout (a.set! i (pteLeafRW pa)) := by
  constructor
  · rw [Array.toList_set!, List.length_set, h.1]
  intro j hj
  simp only [Array.toList_set!, List.getElem_set]
  split
  · have flags : pteLeafRW pa % 1024 = 199 := by
      unfold pteLeafRW
      rw [← Nat.shiftLeft_add_eq_or_of_lt (by decide : 0xc7 < 2^10), Nat.shiftLeft_eq]
      omega
    omega
  · exact h.2 j (by simpa only [Array.toList_set!, List.length_set] using hj)

private theorem Layout.fill {a : Array Nat} (h : Layout a) (is : List Nat) (key pa : Nat → Nat)
    (late : ∀ i, 2 < key i) (used : ∀ i ∈ is, key i < 576 ∨ 1024 ≤ key i) :
    Layout (is.foldl (fun b i => b.set! (key i) (pteLeafRW (pa i))) a) := by
  induction is generalizing a with
  | nil => exact h
  | cons i _ ih =>
    rw [List.forall_mem_cons] at used
    exact ih (h.write (late i) used.1 (pa i)) used.2

private theorem layout : Layout pageTables := by
  have lo := skeleton.fill (List.range' 0 512) (1024 + ·)
    (fun i => if i = Sys.Mmio.UART.base * 8 / 4096 then UART_PA else DATA_PA + 4096*i)
    (by intro i; omega) (by intro i _; omega)
  have all := lo.fill (List.range' 1 63) (512 + ·) (fun i => BIG_PA + 0x200000*i)
    (by intro i; omega) (by intro i hi; rw [List.mem_range'_1] at hi; omega)
  unfold pageTables
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  exact all

private theorem halves {xs : List Nat} {i x : Nat} (hit : xs[i]? = some x) :
    (xs.flatMap fun e => [e, 0])[2*i]? = some x ∧
    (xs.flatMap fun e => [e, 0])[2*i+1]? = some 0 := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => cases hit
    | cons _ _ => exact ⟨hit, rfl⟩
  | succ i ih =>
    cases xs with
    | nil => cases hit
    | cons _ xs => rw [Nat.mul_succ]; exact ih (xs := xs) hit

private theorem read8 (m : Bytes) (p : Nat) :
    readLE m p 8 = readLE m p 4 + 2^32 * readLE m (p+4) 4 := by
  rw [show p + 4 = p + 1 + 1 + 1 + 1 from rfl]
  simp only [readLE]
  omega

/-- All eight bytes of every PTE lie before the first payload instruction. -/
theorem pte_location {i : Nat} (hi : i < 1536) :
    (ROOT + 8*i) % 8 = 0 ∧ RAM ≤ ROOT + 8*i ∧ ROOT + 8*i + 8 ≤ PAYLOAD := by
  unfold ROOT PAYLOAD RAM; omega

/-- No assumption on the value of any RAM read. The two adjacent file words
are recovered through the physical placement of the accepted PT_LOAD. -/
theorem read_pte {file m} (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    {i : Nat} (hi : i < 1536) :
    readLE m (ROOT + 8*i) 8 = pageTables.toList[i]?.getD 0 := by
  have lt : i < pageTables.toList.length := by rw [layout.1]; exact hi
  have hit := List.getElem?_eq_getElem lt
  obtain ⟨lo, high⟩ := halves hit
  rw [read8, show ROOT + 8*i + 4 = ROOT + 4*(2*i+1) by omega,
    show ROOT + 8*i = ROOT + 4*(2*i) by omega, image.table_word tables lo,
    image.table_word tables high, hit, Nat.mul_zero, Nat.add_zero, Option.getD_some]

theorem code_pte {file m} (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0])) :
    readLE m (ROOT + 8*2) 8 = pteLeafRWX RAM := by
  have lt : 2 < pageTables.toList.length := by rw [layout.1]; decide
  rw [read_pte image tables (by decide), List.getElem?_eq_getElem lt, Option.getD_some]
  exact (layout.2 2 lt).2.1 rfl

/-- The Sv39 subset used by this ELF (privileged ISA v1.12): no NAPOT,
PBMT or other extensions in bits 63:54. Each slot is a single 64-bit LE
load. The walker below supplies the 9-bit index at each level. -/
def entry (m : Bytes) (base slot : Nat) : Option Nat :=
  let e := readLE m (base + 8*slot) 8
  if e < 2^54 then some e else none

def frame (e : Nat) : Nat := e / 1024 * 4096

/-- Exact supervisor data-leaf profile: V,R,W,A,D set and X,U,G,RSW clear.
In particular a store does not require a hardware A/D update. -/
def leaf (e size va : Nat) : Option Nat :=
  if e % 1024 = 0xc7 ∧ frame e % size = 0 then some (frame e + va % size) else none

/-- The production data gigapage only, not a general-purpose MMU. Follow
the PPNs actually loaded from RAM, not hardcoded L1/L0 addresses. `none`
means rejected by this profile, not necessarily an architectural fault.
An implementation must provide coherent LE reads, usable PMP/PMA, and no
stale translations (in particular at the initial SATP write). -/
def walk (satp : Nat) (m : Bytes) (va : Nat) : Option Nat :=
  if satp / 2^60 = 8 ∧ va / 0x40000000 = 1 then do
    let r ← entry m (root satp) (va / 0x40000000 % 512)
    if r % 1024 = 1 then
      let mid ← entry m (frame r) (va / 0x200000 % 512)
      if mid % 1024 = 1 then
        let low ← entry m (frame mid) (va / 4096 % 512)
        leaf low 4096 va
      else leaf mid 0x200000 va
    else none
  else none

private theorem read_bound (m : Bytes) (p n : Nat) : readLE m p n < 256^n := by
  induction n generalizing p with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [readLE, Nat.pow_succ]
    have := (m p).toNat_lt
    have := ih (p+1)
    omega

private def slot (i : Nat) := pageTables.toList[i]?.getD 0

private theorem entry_eq {file m} (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    {base offset i : Nat} (addr : base = ROOT + 8*offset) (hi : offset+i < 1536) :
    entry m base i = some (slot (offset+i)) := by
  have lt : offset+i < pageTables.toList.length := by rw [layout.1]; exact hi
  have hit := List.getElem?_eq_getElem lt
  have lo := image.table_word tables (halves hit).1
  have bound : pageTables.toList[offset+i] < 2^54 := by
    rw [← lo]; exact Nat.lt_trans (read_bound _ _ _) (by decide)
  unfold entry slot
  rw [addr, show ROOT + 8*offset + 8*i = ROOT + 8*(offset+i) by omega,
    read_pte image tables hi, hit, Option.getD_some]
  exact ite_eq_left bound

private theorem root_slot : slot 1 = pteTable L1 := by
  have lt : 1 < pageTables.toList.length := by rw [layout.1]; decide
  rw [slot, List.getElem?_eq_getElem lt, Option.getD_some]
  exact (layout.2 1 lt).1 rfl

private theorem pointer {i : Nat} (hi : i < 512) :
    slot (512+i) % 1024 = 1 ↔ slot (512+i) = pteTable L0 := by
  have lt : 512+i < pageTables.toList.length := by rw [layout.1]; omega
  rw [slot, List.getElem?_eq_getElem lt, Option.getD_some]
  exact ⟨(layout.2 _ lt).2.2.1 (by omega), fun h => by rw [h]; decide⟩

private theorem invalid {i : Nat} (lo : 64 ≤ i) (hi : i < 512) : slot (512+i) = 0 := by
  have lt : 512+i < pageTables.toList.length := by rw [layout.1]; omega
  rw [slot, List.getElem?_eq_getElem lt, Option.getD_some]
  exact (layout.2 _ lt).2.2.2 (by omega) (by omega)

private theorem static (va : Nat) : NativeMapping.translate va =
    if va / 0x40000000 = 1 then
      let mid := slot (512 + va / 0x200000 % 512)
      if mid = pteTable L0 then leaf (slot (1024 + va / 4096 % 512)) 4096 va
      else leaf mid 0x200000 va
    else none := by
  unfold NativeMapping.translate
  change (if va / 0x40000000 = 1 ∧ slot 1 = pteTable L1 then _ else none) = _
  simp only [root_slot, eq_self, and_true]
  rfl

/-- In the data profile no out-of-window address can succeed. This follows
from the unpopulated L1 entries, not a check on the output physical address. -/
theorem translate_range {va p} (hit : NativeMapping.translate va = some p) :
    GP_VA ≤ va ∧ va < GP_VA + 0x8000000 := by
  rw [static] at hit
  split at hit
  · by_cases small : va / 0x200000 % 512 < 64
    · unfold GP_VA; omega
    rw [invalid (Nat.le_of_not_lt small) (Nat.mod_lt _ (by decide))] at hit
    change none = some p at hit
    cases hit
  · cases hit

private theorem data_levels {m satp va e x} (mode : satp / 2^60 = 8)
    (gig : va / 0x40000000 = 1) (top : entry m (root satp) 1 = some (pteTable L1))
    (mid : entry m L1 (va / 0x200000 % 512) = some e)
    (low : entry m L0 (va / 4096 % 512) = some x)
    (tag : e % 1024 = 1 ↔ e = pteTable L0) :
    walk satp m va = if e = pteTable L0 then leaf x 4096 va else leaf e 0x200000 va := by
  rw [walk, ite_eq_left (And.intro mode gig)]
  simp only [gig, show 1 % 512 = 1 from rfl, top, Option.bind_eq_bind,
    Option.bind_some, ite_eq_left (by decide : pteTable L1 % 1024 = 1),
    show frame (pteTable L1) = L1 by decide, mid, tag]
  split
  · rename_i eq
    rw [eq, show frame (pteTable L0) = L0 by decide, low, Option.bind_some]
  · rfl

/-- Exact agreement, including UART and rejections, for every ASID with
this root and mode. All pointer targets and data flags are checked or proved. -/
theorem walk_eq_of_satp {file m satp} (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (mode : satp / 2^60 = 8) (base : root satp = ROOT) (va : Nat) :
    walk satp m va = NativeMapping.translate va := by
  rw [static]
  by_cases gig : va / 0x40000000 = 1
  · rw [ite_eq_left gig]
    have top : entry m (root satp) 1 = some (pteTable L1) := by
      rw [base, entry_eq image tables (i := 1) (show ROOT = ROOT + 8*0 from rfl) (by decide),
        show 0+1 = 1 from rfl, root_slot]
    exact data_levels mode gig top
      (entry_eq image tables (i := va / 0x200000 % 512) (show L1 = ROOT + 8*512 from rfl)
        (by omega))
      (entry_eq image tables (i := va / 4096 % 512) (show L0 = ROOT + 8*1024 from rfl)
        (by omega))
      (pointer (Nat.mod_lt _ (by decide)))
  · rw [walk, ite_eq_right (fun h => gig h.2), ite_eq_right gig]

theorem walk_eq {file m s t} (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready s t) (va : Nat) :
    walk (t.csr CSR_SATP) m va = NativeMapping.translate va :=
  walk_eq_of_satp image tables (boot_mode ready) (boot_root ready) va

end FormLang.Stage2.NativeLive
