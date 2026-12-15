import FormLang.Architecture.ServiceResidentWipeRep
import FormLang.Architecture.ServiceResidentPagesWalk

/-! Byte footprints of the resident terminal programs. The storage names
refer to the fixed addresses in the linked kernel and the layouts in
`arena.inc`, `controller.c` and `request.h`. We do not infer C object
provenance. The frame includes the actual eight page-table pages, both
text segments, and all bytes outside the exact write set. It concerns
explicit stores, not A/D updates by the separate translation model. -/
namespace FormLang.Architecture.ServiceResidentWipe
open Sys.KBootPages (Tenant root)
open BootByteWalk (Bytes readLE word view)
open ServiceResidentPages (arena job Ready walk)

def Scanned (a : Nat) : Prop :=
  (0x600000 ≤ a ∧ a < 0x601000) ∨ (0x107000 ≤ a ∧ a < 0x10d000) ∨
  (0x111000 ≤ a ∧ a < 0x11e000)

def Written (a : Nat) : Prop :=
  (0x101128 ≤ a ∧ a < 0x101138) ∨ (0x1010c4 ≤ a ∧ a < 0x1010cc) ∨ Scanned a

instance (a : Nat) : Decidable (Written a) := by unfold Written Scanned; infer_instance

def writes (b : ByteArray) := targets (decode b).stores
def reads (b : ByteArray) := targets (decode b).scans
def wipe (b : ByteArray) (m : Bytes) := erase (writes b) m

def partialWipe (b : ByteArray) (m : Bytes) (n : Nat) := erase ((writes b).take n) m

variable {b : ByteArray}

theorem lengths (h : check b) : (writes b).length = 10243 ∧ (reads b).length = 10240 := by
  rw [writes,reads,decoded h,target_count,target_count]
  decide

theorem scan_coverage (h : check b) (a : Nat) : Covers (reads b) a ↔ Scanned a := by
  rw [reads,decoded h]
  simp only [resident,ranges,covers_cons,covers_nil,or_false,Scanned]

theorem store_coverage (h : check b) (a : Nat) : Covers (writes b) a ↔ Written a := by
  rw [writes,decoded h]
  simp only [resident,ranges,covers_cons,covers_nil,or_false,Written,Scanned]
  omega

theorem exact (h : check b) (m : Bytes) (a : Nat) :
    wipe b m a = if Written a then 0 else m a := by
  simp only [wipe,erase_exact,store_coverage h]

/-- The complete write footprint bounds even an interrupted run. -/
theorem prefix_bounds (h : check b) (m : Bytes) (n : Nat) :
    ((writes b).take n).length = min n 10243 ∧
    ∀ a, ¬ Written a → partialWipe b m n a = m a := by
  rw [List.length_take,(lengths h).1]
  exact ⟨rfl,fun a off => prefix_frame _ m n a (mt (store_coverage h a).mp off)⟩

/-- A contiguous byte interval, not just a set of word-aligned start addresses. -/
def Zero (m : Bytes) (base size : Nat) : Prop := ∀ i, i < size → m (base+i) = 0

structure Cleared (m : Bytes) : Prop where
  current : word m 0x101128 = 0
  next : word m 0x101130 = 0
  rsp0 : word m 0x1010c4 = 0
  scheduler : Zero m 0x600000 4096
  arenas : ∀ t, Zero m (arena t) 8192
  tokens : ∀ t, word m (job t) = 0
  jobs : ∀ t, Zero m (job t) 16384
  caller : Zero m 0x117020 16384
  tickets : Zero m 0x11b400 16
  bank : ∀ i, i < 16 → Zero m (0x11b800 + 16*i) 16
  staging : Zero m 0x11b900 (8*256)
  slots : ∀ i, i < 16 → Zero m (0x11c100 + 271*i) 271
  storage : Zero m 0x117000 (0x11d1f0 - 0x117000)

theorem cleared (h : check b) (m : Bytes) : Cleared (wipe b m) := by
  have zero (a : Nat) (ha : Written a) : wipe b m a = 0 := by rw [exact h,ite_eq_left ha]
  constructor
  all_goals
    simp only [Zero,word,zero_iff]
    intros
    apply zero
    unfold Written Scanned
    first | omega | (cases ‹Tenant› <;> simp only [arena,job,root] at * <;> omega)

private theorem table_off (t : Tenant) (a : Nat)
    (lo : root t * 4096 ≤ a) (hi : a < (root t + 4)*4096) : ¬ Written a := by
  cases t <;> simp only [root,Written,Scanned] at * <;> omega

/-- Every byte of both four-level page-table blocks survives every prefix. -/
theorem tables (h : check b) (m : Bytes) (n : Nat) (t : Tenant) (a : Nat)
    (lo : root t * 4096 ≤ a) (hi : a < (root t + 4)*4096) :
    partialWipe b m n a = m a :=
  (prefix_bounds h m n).2 a (table_off t a lo hi)

private theorem read_eq {m z : Bytes} (a k : Nat)
    (same : ∀ x, a ≤ x → x < a+k → z x = m x) : readLE z a k = readLE m a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [readLE,readLE,same a (by omega) (by omega),ih (a+1) (fun x lo hi => same x (by omega) (by omega))]

private theorem table_slot (f l i a : Nat) (hl : l < 4) (hi : i < 512)
    (lo : (f+l)*4096 + 8*i ≤ a) (up : a < (f+l)*4096 + 8*i + 8) :
    f*4096 ≤ a ∧ a < (f+4)*4096 := by omega

/-- Any contents of all the wipe targets are compatible with the checked
live table view, including any earlier A/D bits. -/
theorem ready_frame {m z : Bytes} (live : Ready b m)
    (frame : ∀ a, ¬ Written a → z a = m a) : Ready b z := by
  refine ⟨live.image,?_⟩
  intro t l hl i hi
  have eq := live.tables t l hl i hi
  rw [view _ _ i hi] at eq ⊢
  have same (a : Nat) (lo : (root t + l)*4096 + 8*i ≤ a)
      (up : a < (root t + l)*4096 + 8*i + 8) : z a = m a :=
    let bounds := table_slot (root t) l i a hl hi lo up
    frame a (table_off t a bounds.1 bounds.2)
  rw [word,read_eq _ 8 same]
  exact eq

theorem ready_prefix (h : check b) {m : Bytes} (live : Ready b m) (n : Nat) :
    Ready b (partialWipe b m n) := ready_frame live (prefix_bounds h m n).2

theorem ready (h : check b) {m : Bytes} (live : Ready b m) : Ready b (wipe b m) := by
  simpa only [partialWipe,List.take_length,wipe] using ready_prefix h live (writes b).length

/-- If started from the live view, each target still has a supervisor-only
writable identity translation on either root after any explicit-store prefix.
This separate walk query does not assume the answer for a stale TLB. -/
theorem mapped (h : check b) {m : Bytes} (live : Ready b m) (n : Nat) (t : Tenant)
    (a : Nat) (inside : Written a) :
    ∃ L : X86.Leaf, (walk b (partialWipe b m n) t a).1 = some L ∧ L.w ∧ L.u = false ∧
      L.frame + a % 4096 = a := by
  unfold Written Scanned at inside
  rw [(ready_prefix h live n).kernel t a (by omega)]
  exact ⟨_,rfl,rfl,rfl,by simp only; omega⟩

end FormLang.Architecture.ServiceResidentWipe
