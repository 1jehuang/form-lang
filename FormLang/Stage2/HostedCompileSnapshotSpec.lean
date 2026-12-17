import FormLang.Stage2.HostedCompileEntryService
import FormLang.Stage2.HostedCompileRun
import FormLang.Stage2.ProofDriverMemory

/-! Slot 23 after the root read. The resident record is `cursor.image`, not
`frame`: the last sentinel in the resolver's frame is *not* a host store.
All pointers and controls here refer to the ordinary ELF caller. -/
namespace FormLang.Stage2.HostedCompile.RootCopy
open Artifact (codes)
open ProofInbox (Path Root cursor)
open ProofJobs (Cells)
open ProofDriver (write)
open SelfHost SelfHost.Stage1

def root (r : Root) (src : Cells) : ProofImports.File := (codes r.stem,src)

def payload (r : Root) (src : Cells) := (cursor [root r src]).image

def next (r : Root) (src : Cells) := (cursor [root r src]).free

theorem payload_eq (r : Root) (src : Cells) :
    payload r src = codes r.stem ++ 0 :: (src ++ [0]) := by
  simp [payload,cursor,ProofInbox.records,root]

theorem next_eq (r : Root) (src : Cells) :
    next r src = 400000 + r.stem.length + 1 + src.length + 1 := by
  change 400000 + (payload r src).length = _
  rw [payload_eq,List.length_append,List.length_cons,List.length_append,List.length_singleton,
    codes,List.length_map]
  omega

theorem payload_frame (r : Root) (src : Cells) :
    payload r src ++ [0] = ProofImports.frame [root r src] := rfl

/-- The compiler reuses the pathname after the file service. To claim that
all its bytes, including the NUL, survive, separate it from the *actual*
file transfer and record stores. No condition on the unused arenas. -/
structure Apart (p : Nat) (path : Path) (r : Root) (src : Cells) : Prop where
  read : p + path.length < 3500000 ∨ 3500000 + src.length ≤ p
  copy : p + path.length < 400000 ∨ next r src ≤ p

/-- At the continuation only the returned RAM is inspected. `words` is a
fact about that RAM, not the pre-dispatch copy of the name. `Apart.read`
will be needed to derive it from the original input, not to run the loop. -/
structure Input (path : Path) (r : Root) (src : Cells) (s : St) : Prop where
  valid : r.Valid path
  kind : s.regs R.kind = 1
  base : s.regs R.base = 17301504
  serial : s.regs R.serial = 17825792
  budget : s.regs R.budget = 786432
  bound : s.regs R.bound = 2497152
  image : s.regs R.image = 18874368
  name : s.regs R.name = s.regs R.path + r.dir.length
  ext : s.regs R.ext = s.regs R.name + r.stem.length
  words : HostPath.Through s.mem (s.regs R.path) path
  low : 100000 ≤ s.regs R.path
  high : s.regs R.path + path.length < 10000000
  apart : s.regs R.path + path.length < 400000 ∨ next r src ≤ s.regs R.path
  pass : s.mem 50005 = 1
  actual : s.mem 50006 = src.length
  data : At s.mem 3500000 src
  cap : src.length ≤ 131072
  nonempty : src ≠ []
  clean : 0 ∉ src

/-- State exactly at `resolve`, before its diagnostic store or reset.
The frame excludes just the stores of this portion of the caller. -/
structure Copied (path : Path) (r : Root) (src : Cells) (s t : St) : Prop where
  record : At t.mem 400000 (payload r src)
  memory : t.mem = write (Isa.upd (Isa.upd s.mem 75 21) 12004 0) 400000 (payload r src)
  frame : ∀ a, a ≠ 75 → a ≠ 12004 → (a < 400000 ∨ next r src ≤ a) → t.mem a = s.mem a
  status : t.mem 75 = 21
  count : t.mem 12004 = 0
  pass : t.mem 50005 = 1
  actual : t.mem 50006 = src.length
  data : At t.mem 3500000 src
  words : HostPath.Through t.mem (t.regs R.path) path
  pathPtr : t.regs R.path = s.regs R.path
  name : t.regs R.name = t.regs R.path + r.dir.length
  ext : t.regs R.ext = t.regs R.name + r.stem.length
  marked : t.regs R.ext ≠ 0
  kind : t.regs R.kind = 1
  base : t.regs R.base = 17301504
  serial : t.regs R.serial = 17825792
  budget : t.regs R.budget = 786432
  bound : t.regs R.bound = 2497152
  image : t.regs R.image = 18874368
  n : t.regs R.n = src.length
  pointer : t.regs R.p = 3500000 + src.length
  free : t.regs R.free = next r src
  left : t.regs R.left = 786432 - src.length
  room : t.regs R.free < t.regs R.bound
  regs : ∀ a, a ≠ R.n → a ≠ R.p → a ≠ R.free → a ≠ R.left → t.regs a = s.regs a

namespace Copied
variable {path : Path} {r : Root} {src : Cells} {s t : St} (h : Copied path r src s t)
include h

theorem low {a : Nat} (small : a < 400000) (diag : a ≠ 75) (num : a ≠ 12004) :
    t.mem a = s.mem a := h.frame a diag num (.inl small)

theorem cursor_eq :
    HostPath.cells t.mem 400000 (t.regs R.free - 400000) = (cursor [root r src]).image ∧
    t.regs R.free = (cursor [root r src]).free ∧ t.regs R.left = (cursor [root r src]).left := by
  refine ⟨?_,h.free,?_⟩
  · rw [h.free]
    change ProofDriver.read t.mem 400000 (400000 + (payload r src).length - 400000) = _
    rw [Nat.add_sub_cancel_left,ProofDriver.read_eq h.record]
    rfl
  · rw [h.left]; simp [cursor,ProofImports.raw,root]

theorem stream : HostPath.cells t.mem 400000 (t.regs R.free - 400000) ++ [0] =
    ProofImports.frame [root r src] := by
  rw [h.cursor_eq.1]; rfl

theorem untouched : t.mem (t.regs R.free) = s.mem (t.regs R.free) := by
  rw [h.free]
  have lo : 400000 ≤ next r src := by rw [next_eq]; omega
  exact h.frame _ (by omega) (by omega) (.inr (Nat.le_refl _))

/-- The full *host* frame would require an extra zero, not supplied by
this caller. The prefix theorem `stream` needs no such assumption. -/
theorem full : At t.mem 400000 (ProofImports.frame [root r src]) ↔ s.mem (t.regs R.free) = 0 := by
  rw [← payload_frame,At_append,At_cons,← h.untouched,h.free]
  exact ⟨fun ok => ok.2.1,fun z => ⟨h.record,z,At_nil _ _⟩⟩

end Copied
end FormLang.Stage2.HostedCompile.RootCopy
