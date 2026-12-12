import Std

/-! Architectural CPL3 byte translations for the fixed paired ELF. The wrapper
pins the ELF loader map and non-table bytes. Frames below are physical PFNs. -/
namespace FormLang.Sys.KBootPages

inductive Tenant where | a | b
inductive Access where | read | write | fetch deriving DecidableEq

def root : Tenant → Nat | .a => 259 | .b => 269
def slot : Tenant → Nat | .a => 1 | .b => 2
def peer : Tenant → Tenant | .a => .b | .b => .a

def le (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (b[off]?.getD 0).toNat + 256 * le b (off+1) n

/-- Second PT_LOAD: file offset 8192, physical 0x101000. -/
def entry (b : ByteArray) (frame i : Nat) :=
  le b (8192 + (frame - 257) * 4096 + i * 8) 8

def expected (t : Tenant) (level i : Nat) : Nat :=
  match level with
  | 0 => if i = 0 then (root t + 1)*4096 + 7 else 0
  | 1 => if i = 0 then (root t + 2)*4096 + 7 else 0
  | 2 => if i = 0 then 131 else if i = 1 then (root t + 3)*4096 + 7
         else if i = 2 then 2^63 + 0x400083 else if i = 3 then 2^63 + 0x600083 else 0
  | _ => if i = 0 then 0x200005 else
         if i = slot t then 2^63 + (root t + 4)*4096 + 7 else
         if i = 4 then 2^63 + (root t + 5)*4096 + 7 else 0

def check (b : ByteArray) : Bool :=
  decide (b.size ≥ 0x18000) && [Tenant.a, .b].all fun t =>
    (List.range 4).all fun l => (List.range 512).all fun i =>
      entry b (root t + l) i == expected t l i

theorem checked {b : ByteArray} (h : check b) (t : Tenant) (l : Nat) (hl : l < 4)
    (i : Nat) (hi : i < 512) : entry b (root t + l) i = expected t l i := by
  have ht : t ∈ [Tenant.a, .b] := by cases t <;> simp
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.2 t ht l hl i hi

/-- P and US at every level, RW for writes, NX clear for fetches. -/
def permit (k : Access) (e : Nat) : Prop :=
  e % 2 = 1 ∧ e / 4 % 2 = 1 ∧ (k = .write → e / 2 % 2 = 1) ∧
    (k = .fetch → e / 2^63 = 0)

def pfn (e : Nat) := e / 4096 % 2^40
def index (v shift : Nat) := v / 2^shift % 512

/-- Necessary conditions, not a fault oracle. Even noncanonical inputs and
reserved-bit faults need not be excluded. Large leaves use PS at PDPT/PD. -/
def Walk (b : ByteArray) (cr3Frame : Nat) (k : Access) (v p : Nat) : Prop :=
  let a := entry b cr3Frame (index v 39)
  let c := entry b (pfn a) (index v 30)
  let d := entry b (pfn c) (index v 21)
  let e := entry b (pfn d) (index v 12)
  permit k a ∧ permit k c ∧
    ((c / 128 % 2 = 1 ∧ p = pfn c / 262144 * 2^30 + v % 2^30) ∨
    (permit k d ∧ ((d / 128 % 2 = 1 ∧ p = pfn d / 512 * 2^21 + v % 2^21) ∨
    (permit k e ∧ p = pfn e * 4096 + v % 4096))))

private theorem step {b : ByteArray} (h : check b) (t : Tenant) (l i : Nat)
    (hl : l < 3) (hi : i < 512) (k : Access)
    (ok : permit k (entry b (root t + l) i)) :
    pfn (entry b (root t + l) i) = root t + (l+1) ∧
    entry b (root t + l) i / 128 % 2 ≠ 1 := by
  rw [checked h t l (by omega) i hi] at ok ⊢
  have u := ok.2.1
  have casesL : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases casesL with rfl | rfl | rfl <;> simp only [expected] at u ⊢ <;>
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [h0, h1] at u ⊢ <;>
    first | (cases t <;> decide) | (by_cases h2 : i = 2 <;> by_cases h3 : i = 3 <;> simp [h2,h3] at u)

def privateByte (t : Tenant) (p : Nat) : Prop :=
  (root t + 4)*4096 ≤ p ∧ p < (root t + 6)*4096

theorem confinement {b : ByteArray} (h : check b) (t : Tenant) (k : Access) (v p : Nat)
    (w : Walk b (root t) k v p) :
    (0x200000 ≤ p ∧ p < 0x201000 ∧ k ≠ .write) ∨ (privateByte t p ∧ k ≠ .fetch) := by
  unfold Walk at w
  dsimp only at w
  have idx (n) : index v n < 512 := Nat.mod_lt _ (by decide)
  have a := step h t 0 _ (by decide) (idx 39) k w.1
  simp only [Nat.add_zero, Nat.reduceAdd] at a
  rw [a.1] at w
  have c := step h t 1 _ (by decide) (idx 30) k w.2.1
  simp only [Nat.reduceAdd] at c
  have wc := w.2.2.resolve_left (fun x => c.2 x.1)
  rw [c.1] at wc
  have d := step h t 2 _ (by decide) (idx 21) k wc.1
  simp only [Nat.reduceAdd] at d
  have wd := wc.2.resolve_left (fun x => d.2 x.1)
  rw [d.1, checked h t 3 (by decide) _ (idx 12)] at wd
  have off : v % 4096 < 4096 := Nat.mod_lt _ (by decide)
  simp only [expected, permit, pfn] at wd
  unfold privateByte
  repeat' split at wd
  all_goals clear w wc a c d; cases t <;> cases k <;> simp [root] at wd ⊢ <;> omega

theorem no_cross {b : ByteArray} (h : check b) (t : Tenant) (k : Access) (v p : Nat)
    (w : Walk b (root t) k v p) : ¬ privateByte (peer t) p := by
  have x := confinement h t k v p w
  cases t <;> simp [privateByte, peer, root] at x ⊢ <;> omega

def jobCR3 (b : ByteArray) (t : Tenant) := entry b (root t + 6) 1

def accept (b : ByteArray) := check b &&
  [Tenant.a, .b].all fun t => jobCR3 b t == root t * 4096

theorem linked_no_cross {b : ByteArray} (h : accept b) (t : Tenant) (k : Access) (v p : Nat)
    (w : Walk b (jobCR3 b t / 4096) k v p) : ¬ privateByte (peer t) p := by
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rw [h.2 t (by cases t <;> simp), Nat.mul_div_cancel _ (by decide)] at w
  exact no_cross h.1 t k v p w

end FormLang.Sys.KBootPages
