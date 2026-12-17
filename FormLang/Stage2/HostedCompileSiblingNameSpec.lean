import FormLang.Stage2.HostedCompileEntryInit
import FormLang.Stage2.ProofInboxCursor
import FormLang.Stage2.ProofDriverMemory

/-! The sibling request in `bootstrap/compile.form`, starting with `start`
on the first word of one name in the resolver reply. The root and literal
are caller bytes in the current RAM. Neither a directory observation nor
a slot 20 execution is part of the request construction. -/
namespace FormLang.Stage2.HostedCompile.SiblingName
open SelfHost
open ProofInbox (Path Root cursor data suffix sibling)
open ProofImports (File)
open ProofJobs (Cells)

/-- Include the NUL in the caller's two separation requirements. The root
and `.form` literal need not be separated from one another. -/
structure Apart (p : Nat) (xs : Path) : Prop where
  path : p + xs.length < 200000 ∨ 204096 ≤ p
  records : p + xs.length < 400000 ∨ 2497152 ≤ p

structure Input (s : St) (q : Path) (r : Root) (fs : List File) (name : Cells) : Prop where
  valid : r.Valid q
  request : ProofInbox.Request r.dir name
  guards : ProofInbox.guards r.dir (cursor fs) name = true
  fits : ProofInbox.Fits fs
  stream : At s.mem (s.regs R.start) (name ++ [0])
  low : 17825792 ≤ s.regs R.start
  end_le : s.regs R.start + name.length + 1 ≤ s.regs R.last
  high : s.regs R.last ≤ 17825792 + 786432
  free : s.regs R.free = (cursor fs).free
  left : s.regs R.left = (cursor fs).left
  bound : s.regs R.bound = 2497152
  namePtr : s.regs R.name = s.regs R.path + r.dir.length
  root : Entry.Placed s.mem (s.regs R.path) q
  literal : Entry.Placed s.mem (s.mem 1013) suffix
  rootApart : Apart (s.regs R.path) q
  literalApart : Apart (s.mem 1013) suffix

/-- Immediately before the port store on line 202. Only the name and its
NUL have been written in the record arena. In particular the destination
for the body is still untouched and `left` is still the old budget. -/
structure Prepared (s t : St) (r : Root) (fs : List File) (name : Cells) : Prop where
  record : At t.mem (cursor fs).free (name ++ [0])
  words : HostPath.Through t.mem 200000 (sibling r.dir name)
  start : t.regs R.start = s.regs R.start + name.length + 1
  free : t.regs R.free = data (cursor fs) name
  mode : t.mem 50000 = 2
  path : t.mem 50001 = 200000
  dest : t.mem 50002 = data (cursor fs) name
  limit : t.mem 50003 = ProofInbox.limit (cursor fs) name
  width : t.mem 50004 = 1
  status : t.mem 75 = 22
  regs : ∀ a, a ≠ R.start → a ≠ R.free → a ≠ R.q → a ≠ R.p → a ≠ R.stem → a ≠ R.ch →
    a ≠ R.limit → t.regs a = s.regs a
  frame : ∀ i, i ≠ 75 → (i < 50000 ∨ 50005 ≤ i) → (i < 200000 ∨ 204096 ≤ i) →
    (i < (cursor fs).free ∨ data (cursor fs) name ≤ i) → t.mem i = s.mem i

end FormLang.Stage2.HostedCompile.SiblingName
