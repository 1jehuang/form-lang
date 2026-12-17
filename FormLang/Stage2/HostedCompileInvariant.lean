import FormLang.Stage2.HostedCompileResponse
import FormLang.Stage2.HostedCompileSnapshotService
import FormLang.Stage2.HostedCompileSiblingNameSpec

/-!
# Live caller data during import resolution

In the middle of a batch only the already appended records are present.
Even the extra word at the free cursor is unconstrained. Neither pathname
has to be at a particular address or separate from the other one.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Resolve
open HostedProof (reply Reset Guest Dispatch guest_reply reply_low)
open Assemble (counter)

variable {i : Nat} {t : St}
open ProofInbox (Path Root suffix cursor records wire Batch ReadCall ReadRounds observations)
open SiblingName (Apart)
open ProofJobs (Cells)
open Artifact (Bytes)

variable {seed : Bytes} {q : Path} {r : Root} {u : St} {more : List File}
open ProofImports (stems)

/-- Live driver state during compilation: exit status, literal indices,
formatting scratch, argument strings and the indexed resource table. -/
def DriverWord (i : Nat) := i = 64 ∨ (1000 ≤ i ∧ i < 4000) ∨
    (100000 ≤ i ∧ i < 200000) ∨ (300000 ≤ i ∧ i < 332768)

def Arguments (s t : St) : Prop := ∀ i, DriverWord i → t.mem i = s.mem i

theorem Arguments.argv (a : Arguments s t) (i : Nat) (lo : 100000 ≤ i) (hi : i < 200000) :
    t.mem i = s.mem i := a i (.inr (.inr (.inl ⟨lo,hi⟩)))

theorem Arguments.trans (a : Arguments s t) (b : Arguments t u) : Arguments s u :=
  fun i cell => (b i cell).trans (a i cell)

structure Fixed (s : St) (q : Path) (r : Root) : Prop where
  valid : r.Valid q
  base : s.regs R.base = 17301504
  bound : s.regs R.bound = 2497152
  serial : s.regs R.serial = 17825792
  budget : s.regs R.budget = 786432
  image : s.regs R.image = 18874368
  kind : s.regs R.kind = 1
  ext : s.regs R.ext ≠ 0
  name : s.regs R.name = s.regs R.path + r.dir.length
  internal : s.mem 131 = 0
  mode : s.mem 12012 = 524288
  clear : s.mem 8500000 = 0
  root : Entry.Placed s.mem (s.regs R.path) q
  literal : Entry.Placed s.mem (s.mem 1013) suffix
  rootApart : Apart (s.regs R.path) q
  literalApart : Apart (s.mem 1013) suffix

structure Held (s : St) (q : Path) (r : Root) (files : List File) : Prop extends Fixed s q r where
  data : At s.mem 400000 (records files)
  free : s.regs R.free = (cursor files).free
  left : s.regs R.left = (cursor files).left

theorem Held.input (h : Held s q r files) (snap : Snapshot true files) : Input s files :=
  ⟨snap,h.data,h.free,h.base,h.bound,h.kind,h.mode⟩

structure Queue (s : St) (q : Path) (r : Root) (files more : List File) : Prop extends Held s q r files where
  low : 17825792 ≤ s.regs R.start
  last : s.regs R.start + (wire (stems more)).length = s.regs R.last
  high : s.regs R.last ≤ 17825792 + 786432
  unread : At s.mem (s.regs R.start) (wire (stems more))

def live (a : Fin 23) := a = R.base ∨ a = R.bound ∨ a = R.serial ∨ a = R.budget ∨
    a = R.image ∨ a = R.kind ∨ a = R.ext ∨ a = R.name ∨ a = R.path

def protectedCell (i : Nat) := i = 131 ∨ i = 12012 ∨ i = 8500000 ∨ i = 1013 ∨
    (100000 ≤ i ∧ i < 10000000 ∧ (i < 200000 ∨ 204096 ≤ i) ∧ (i < 400000 ∨ 2497152 ≤ i))

private theorem keepPath {p : Nat} {xs : Path} (h : Entry.Placed s.mem p xs) (away : Apart p xs)
    (mem : ∀ i, protectedCell i → t.mem i = s.mem i) : Entry.Placed t.mem p xs := by
  obtain ⟨words,lo,hi,sep⟩ := h
  obtain ⟨clean,data⟩ := HostPath.through_exact.mp words
  refine ⟨HostPath.through_exact.mpr ⟨clean,(HostedFile.cells_eq ?_).trans data⟩,lo,hi,sep⟩
  intro i bound
  obtain ⟨other,records⟩ := away
  exact mem (p+i) (.inr (.inr (.inr (.inr (by omega)))))

theorem Fixed.keep (h : Fixed s q r) (reg : ∀ a, live a → t.regs a = s.regs a)
    (mem : ∀ i, protectedCell i → t.mem i = s.mem i) : Fixed t q r := by
  have pp := reg R.path (by unfold live; decide)
  have lit := mem 1013 (by unfold protectedCell; decide)
  refine ⟨h.valid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (reg _ (by unfold live; decide)).trans h.base
  · exact (reg _ (by unfold live; decide)).trans h.bound
  · exact (reg _ (by unfold live; decide)).trans h.serial
  · exact (reg _ (by unfold live; decide)).trans h.budget
  · exact (reg _ (by unfold live; decide)).trans h.image
  · exact (reg _ (by unfold live; decide)).trans h.kind
  · rw [reg R.ext (by unfold live; decide)]; exact h.ext
  · rw [reg R.name (by unfold live; decide),pp]; exact h.name
  · exact (mem _ (by unfold protectedCell; decide)).trans h.internal
  · exact (mem _ (by unfold protectedCell; decide)).trans h.mode
  · exact (mem _ (by unfold protectedCell; decide)).trans h.clear
  · rw [pp]; exact keepPath h.root h.rootApart mem
  · rw [lit]; exact keepPath h.literal h.literalApart mem
  · rw [pp]; exact h.rootApart
  · rw [lit]; exact h.literalApart

end Resolve
end FormLang.Stage2.HostedCompile
