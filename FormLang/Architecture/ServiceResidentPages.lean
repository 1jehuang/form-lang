import FormLang.Sys.KBootPages

/-! Page and placement gate for the resident `SERVICE=1` ELF32 image. The
controller may grow, but neither it nor BSS may overlap the user load or the
file-backed page tables. This is not a code-identity or boot execution check.
In particular both job templates have nonzero tokens in the ELF. Keeping B
idle is a runtime obligation, not an assumption needed for confinement. -/
namespace FormLang.Architecture.ServiceResidentPages
open Sys.KBootPages

/-- ELF32 program header field. `envelope` checks the header position and stride. -/
def field (b : ByteArray) (i d : Nat) := le b (52 + 32*i + d) 4

def segment (b : ByteArray) (i off pa filesz memsz flags : Nat) :=
  decide (field b i 0 = 1 ∧ field b i 4 = off ∧ field b i 8 = pa ∧ field b i 12 = pa ∧
    field b i 16 = filesz ∧ field b i 20 = memsz ∧ field b i 24 = flags ∧ field b i 28 = 4096 ∧
    0 < filesz ∧ filesz ≤ memsz ∧ off % 4096 = 0 ∧ pa % 4096 = 0 ∧ off + filesz ≤ b.size)

/-- Identity-placed supervisor RX, data RW with optional BSS, controller RX,
then a single bounded user RX segment. No additional load may override them. -/
def envelope (b : ByteArray) : Bool :=
  decide (le b 0 7 = 0x010101464c457f ∧ le b 16 4 = 0x30002 ∧ le b 20 4 = 1 ∧
    le b 24 4 = 0x100010 ∧ le b 28 4 = 52 ∧ le b 40 2 = 52 ∧ le b 42 2 = 32 ∧ le b 44 2 = 5 ∧
    field b 4 0 = 0x6474e551 ∧ field b 4 16 = 0 ∧ field b 4 20 = 0 ∧ field b 4 24 = 6) &&
  segment b 0 0x1000 0x100000 (field b 0 16) (field b 0 16) 5 &&
  segment b 1 0x2000 0x101000 0x16000 (field b 1 20) 6 &&
  segment b 2 0x18000 (field b 2 12) (field b 2 16) (field b 2 16) 5 &&
  segment b 3 (field b 3 4) 0x200000 (field b 3 16) (field b 3 16) 5 &&
  decide (0x10 < field b 0 16 ∧ field b 0 16 ≤ 4096 ∧
    0x101000 + field b 1 20 ≤ field b 2 12 ∧ field b 2 12 + field b 2 16 ≤ 0x200000 ∧
    0x18000 + field b 2 16 ≤ field b 3 4 ∧ field b 3 16 ≤ 4096)

def job (t : Tenant) := (root t + 6)*4096
def arena (t : Tenant) := (root t + 4)*4096
def dataVA (t : Tenant) := 0x200000 + slot t * 4096

/-- Job header, saved R12, and the five initial IRET words. -/
def template (read : Nat → Nat) (t : Tenant) : Prop :=
  read 0 = job t ∧ read 8 = root t * 4096 ∧ read 16 = job (peer t) ∧
  read 24 = arena t ∧ read 32 = dataVA t ∧ read 40 = 3 ∧ read 0x3f68 = dataVA t ∧
  read 0x3fd8 = 0x200000 ∧ read 0x3fe0 = 0x23 ∧ read 0x3fe8 = 0x202 ∧
  read 0x3ff0 = 0x205000 ∧ read 0x3ff8 = 0x1b

instance (read : Nat → Nat) (t : Tenant) : Decidable (template read t) := by
  unfold template
  infer_instance

def jobWord (b : ByteArray) (t : Tenant) (d : Nat) :=
  le b (0x2000 + (job t + d - 0x101000)) 8

/-- Accept the ELF itself, not a synthetic table snapshot. -/
def check (b : ByteArray) : Bool :=
  envelope b && Sys.KBootPages.accept b &&
    [Tenant.a, .b].all fun t => decide (template (jobWord b t) t)

variable {b : ByteArray}

theorem checked (h : check b) : envelope b ∧ Sys.KBootPages.accept b ∧
    ∀ t, template (jobWord b t) t := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun t => h.2 t (by cases t <;> simp)⟩

theorem pages (h : check b) : Sys.KBootPages.check b :=
  (Bool.and_eq_true_iff.mp (checked h).2.1).1

theorem cr3 (h : check b) (t : Tenant) : jobCR3 b t = root t * 4096 := by
  have ok := (checked h).2.1
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
  exact ok.2 t (by cases t <;> simp)

/-- The supervisor-only physical ranges exclude exactly the *backings* of
both arena aliases and the RX page. They include both job stacks, both page
table blocks, the IDT, `current`, `next`, controller, and all of GP at 6 MiB. -/
def supervisor (p : Nat) : Prop :=
  p < 0x107000 ∨ 0x109000 ≤ p ∧ p < 0x111000 ∨
  0x113000 ≤ p ∧ p < 0x200000 ∨ 0x201000 ≤ p

structure Isolated (t : Tenant) (k : Access) (p : Nat) : Prop where
  target : (0x200000 ≤ p ∧ p < 0x201000 ∧ k ≠ .write) ∨ (privateByte t p ∧ k ≠ .fetch)
  noPeer : ¬ privateByte (peer t) p
  noSupervisor : ¬ supervisor p

theorem isolated {t : Tenant} {k : Access} {p : Nat}
    (target : (0x200000 ≤ p ∧ p < 0x201000 ∧ k ≠ .write) ∨
      (privateByte t p ∧ k ≠ .fetch)) : Isolated t k p := by
  refine ⟨target, ?_, ?_⟩
  all_goals cases t <;> simp only [privateByte, peer, root, supervisor] at target ⊢ <;> omega

/-- The common text page is never writable. An address writable by one
root is inaccessible to the other, even for reads and instruction fetches. -/
theorem no_shared_write {p : Nat} {t : Tenant} {k : Access}
    (a : Isolated t .write p) (b : Isolated (peer t) k p) : False := by
  have own := (a.target.resolve_left (fun h => h.2.2 rfl)).1
  exact b.noPeer (by cases t <;> exact own)

theorem linked (h : check b) (t : Tenant) (k : Access) (v p : Nat)
    (w : Walk b (jobCR3 b t / 4096) k v p) : Isolated t k p := by
  rw [cr3 h, Nat.mul_div_cancel _ (by decide)] at w
  exact isolated (confinement (pages h) t k v p w)

end FormLang.Architecture.ServiceResidentPages
