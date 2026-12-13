import FormLang.Backend.X64Abi
import FormLang.Sys.KBootPages

/-! Paired formboot placement for `pro 0`. Shift byte pointers by KBASE and
word pointers by KBASE/8. The resulting direct-map memory keys are *low VAs*,
not PFNs. Each job needs its own view. This is an address correspondence, not
execution of the launcher, or a claim that shifted pointers are canonical. -/
namespace FormLang.Backend.X64.Placement
open Sys.KBootPages

def dataVA (t : Tenant) := 0x200000 + slot t * 4096
def dataPA (t : Tenant) := (root t + 4) * 4096
def fileBase (t : Tenant) := 8192 + (root t + 4 - 257) * 4096

theorem patch_offsets : fileBase .a = 0x8000 ∧ fileBase .b = 0x12000 := by decide

/-- boot.S job record and initial saved R12/RSP. KBootPages.accept alone
checks the CR3 field but not these fields. -/
def layout (b : ByteArray) (t : Tenant) : Bool :=
  let job := entry b (root t + 6)
  job 3 == dataPA t && job 4 == dataVA t &&
  job (2048 - 22 + 3) == dataVA t && job (2048 - 2) == 0x205000

/-- `lea 24(%r12), %rsi; shr $3, %rsi`, and the CALL return slot. -/
def cursor (t : Tenant) := (dataVA t + 24) / 8
def base (t : Tenant) := X86.KBASE / 8 + cursor t
def sp := X86.KBASE + (0x205000 - 8)

theorem saved {b : ByteArray} {t : Tenant} (h : layout b t) :
    let job := entry b (root t + 6)
    job 3 = dataPA t ∧ job 4 = dataVA t ∧
    X86.KBASE / 8 + (job 2029 + 24) / 8 = base t ∧
    X86.KBASE + (job 2046 - 8) = sp := by
  simp only [layout, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, by rw [show entry b (root t + 6) 2029 = dataVA t from h.1.2]; rfl,
    by rw [show entry b (root t + 6) 2046 = 0x205000 from h.2]; rfl⟩

theorem stack : X86.KBASE + 48 ≤ sp ∧ sp < W ∧ sp % 16 = 8 := by decide

theorem frame_bytes (v : Nat) : frame sp v ↔ 0x204fc8 ≤ v ∧ v < 0x205000 := by
  rfl

theorem scaled (t : Tenant) (j : Nat) :
    0 + 8 * (base t + j) = X86.KBASE + (dataVA t + 24 + 8*j) := by
  have h : 8 * base t = X86.KBASE + (dataVA t + 24) := by cases t <;> decide
  omega

/-- All eight bytes lie in the private data page, strictly below the frame. -/
theorem word_bytes (t : Tenant) {j i : Nat} (hj : j < 256) (hi : i < 8) :
    let v := 0 + 8 * (base t + j) - X86.KBASE + i
    v = dataVA t + 24 + 8*j + i ∧ v < dataVA t + 4096 ∧ v < sp - 48 - X86.KBASE := by
  have eq := congrArg (fun a => a - X86.KBASE + i) (scaled t j)
  have lim : sp - 48 - X86.KBASE = 0x204fc8 := by decide
  have bound : dataVA t + 4096 ≤ 0x204fc8 := by cases t <;> decide
  dsimp only at eq ⊢
  omega

/-- Span for X64Guest with the zero-base environment of X64Invoke. -/
theorem span {x : XSt} (hx : x.r RSP = sp) (t : Tenant) {n : Nat} (hn : n ≤ 256) :
    ∀ j, j < n → Win (wEnv 0 x) (base t + j) := by
  intro j hj
  change X86.KBASE ≤ 0 + 8 * (base t + j) ∧ 0 + 8 * (base t + j) < W ∧
    ¬ frame (x.r RSP) (0 + 8 * (base t + j) - X86.KBASE)
  rw [hx, scaled, frame_bytes]
  cases t <;> simp [X86.KBASE, dataVA, slot] <;> omega

/-- Unshifted RSI fails even for a single word, regardless of RSP. -/
theorem raw_fails (x : XSt) (t : Tenant) : ¬ Win (wEnv 0 x) (cursor t) := by
  intro h
  exact (show ¬ X86.KBASE ≤ 0 + 8 * cursor t by cases t <;> decide) h.1

/-- Exact private-page translations under the checked job CR3, including
permission. `Walk` models necessary conditions, not fault-free execution. -/
private theorem page {b : ByteArray} (h : accept b) (t : Tenant) (k : Access)
    (v p l f : Nat) (lo : 0x200000 ≤ v) (hi : v < 0x400000)
    (idx : index v 12 = l) (hl : l < 512)
    (leaf : expected t 3 l = 2^63 + f * 4096 + 7) (hf : f < 512) :
    Walk b (jobCR3 b t / 4096) k v p ↔ k ≠ .fetch ∧ p = f * 4096 + v % 4096 := by
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have i39 : index v 39 = 0 := by simp [index]; omega
  have i30 : index v 30 = 0 := by simp [index]; omega
  have i21 : index v 21 = 1 := by simp [index]; omega
  have e0 := checked h.1 t 0 (by decide) 0 (by decide)
  have e1 := checked h.1 t 1 (by decide) 0 (by decide)
  have e2 := checked h.1 t 2 (by decide) 1 (by decide)
  have e3 := (checked h.1 t 3 (by decide) l hl).trans leaf
  rw [h.2 t (by cases t <;> simp), Nat.mul_div_cancel _ (by decide)]
  unfold Walk
  dsimp only
  rw [i39, i30, i21, idx, ← Nat.add_zero (root t), e0]
  have pf (n : Nat) (hn : n ≤ 3) : pfn ((root t + n)*4096 + 7) = root t + n := by
    cases t <;> simp [pfn, root] <;> omega
  simp only [expected, Nat.one_ne_zero, ↓reduceIte, pf 1 (by decide), e1, pf 2 (by decide), e2,
    pf 3 (by decide), e3]
  have last : pfn (2^63 + f * 4096 + 7) = f := by simp [pfn]; omega
  rw [last]
  cases t <;> cases k <;> simp [permit, root] <;> omega

/-- Includes the three launcher fields as well as the payload. -/
theorem data_walk {b : ByteArray} (h : accept b) (t : Tenant) (k : Access)
    {off : Nat} (ho : off < 4096) (p : Nat) :
    Walk b (jobCR3 b t / 4096) k (dataVA t + off) p ↔
      k ≠ .fetch ∧ p = dataPA t + off := by
  have m : (dataVA t + off) % 4096 = off := by
    cases t <;> simp [dataVA, slot] <;> omega
  rw [page h t k _ p (slot t) (root t + 4), m]
  · rfl
  all_goals cases t <;> first | decide | (simp [dataVA, slot, index]; omega)

theorem stack_walk {b : ByteArray} (h : accept b) (t : Tenant) (k : Access)
    {v : Nat} (hv : frame sp v) (p : Nat) :
    Walk b (jobCR3 b t / 4096) k v p ↔
      k ≠ .fetch ∧ p = (root t + 5) * 4096 + (v - 0x204000) := by
  rw [frame_bytes] at hv
  rw [page h t k _ p 4 (root t + 5), show v % 4096 = v - 0x204000 by omega]
  all_goals first | omega | (simp [index]; omega) | (cases t <;> decide)

/-- Even across the model/physical distinction, a payload byte cannot alias
any save or return byte under the same tenant's checked CR3. -/
theorem separated {b : ByteArray} (h : accept b) (t : Tenant)
    {j i v p : Nat} (hj : j < 256) (hi : i < 8) (hv : frame sp v)
    (rd : Walk b (jobCR3 b t / 4096) .read (0 + 8 * (base t + j) - X86.KBASE + i) p)
    (k : Access) : ¬ Walk b (jobCR3 b t / 4096) k v p := by
  rw [(word_bytes t hj hi).1, Nat.add_assoc (dataVA t + 24), Nat.add_assoc (dataVA t),
    data_walk h t _ (by omega)] at rd
  rw [stack_walk h t k hv]
  unfold dataPA at rd
  omega

/-- Project the patched PT_LOAD words to the model's low-VA keys. This is
initial data only. The live stack and all unrelated keys are supplied by `rest`. -/
def view (b : ByteArray) (t : Tenant) (rest : Nat → Nat) (v : Nat) :=
  if dataVA t ≤ v ∧ v + 8 ≤ dataVA t + 4096 then
    Sys.KBootPages.le b (fileBase t + (v - dataVA t)) 8
  else rest v

theorem payload_word (b : ByteArray) (t : Tenant) (rest : Nat → Nat)
    {j : Nat} (hj : j < 256) :
    view b t rest (0 + 8 * (base t + j) - X86.KBASE) = entry b (root t + 4) (3 + j) := by
  have eq : 0 + 8 * (base t + j) - X86.KBASE = dataVA t + 24 + 8*j := by
    rw [scaled, Nat.add_sub_cancel_left]
  rw [eq, view, ite_eq_left (by omega)]
  rw [show dataVA t + 24 + 8*j - dataVA t = (3+j)*8 by omega]
  rfl

theorem stack_word (b : ByteArray) (t : Tenant) (rest : Nat → Nat)
    {v : Nat} (hv : frame sp v) : view b t rest v = rest v := by
  rw [frame_bytes] at hv
  have lim : dataVA t + 4096 ≤ 0x204000 := by cases t <;> decide
  rw [view, ite_eq_right (by omega)]

private theorem read_bound (b : ByteArray) (off n : Nat) :
    Sys.KBootPages.le b off n < 256 ^ n := by
  induction n generalizing off with
  | zero => simp [Sys.KBootPages.le]
  | succ n ih =>
    rw [Sys.KBootPages.le, Nat.pow_succ]
    have := (b[off]?.getD 0).toNat_lt
    specialize ih (off + 1)
    omega

/-- Total ISA memory for the two memory premises of Invoke.sysv. Values
outside Win are immaterial. `rest` includes the post-CALL return address. -/
def isaMem (b : ByteArray) (t : Tenant) (rest : Nat → Nat) (a : Nat) :=
  view b t rest (0 + 8 * a - X86.KBASE)

theorem memory {x : XSt} {b : ByteArray} {t : Tenant} {rest : Nat → Nat}
    (hm : x.m.mem = view b t rest) (hw : ∀ v, rest v < W) :
    (∀ a, Win (wEnv 0 x) a → x.m.mem (0 + 8 * a - X86.KBASE) = isaMem b t rest a) ∧
    (∀ a, Win (wEnv 0 x) a → isaMem b t rest a < W) := by
  constructor
  · intro a _
    rw [hm]; rfl
  · intro a _
    unfold isaMem view
    split
    · exact read_bound b _ 8
    · exact hw _

end FormLang.Backend.X64.Placement
