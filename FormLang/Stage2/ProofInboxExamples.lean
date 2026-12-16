import FormLang.Stage2.ProofInbox

/-! Small cases reduce in the kernel. The executable `#guard` cases exercise
boundary lengths and real sibling bytes, not proofs of running the OS. -/
namespace FormLang.Stage2.ProofInbox.Examples
open Artifact (codes)
open ProofSource (ascii)

private def bytes (s : String) : Path := s.toList.map Char.toUInt8

private def full (bs : Path) : HostFile.Read :=
  ⟨(1,bs.length),(1,bs.length),bs.length,bs,bs.length,true⟩

private def tiny : Observations := fun p =>
  if p = bytes "d/R-1.form" then some (full (bytes "import A\nimport B\nimport A\nr"))
  else if p = bytes "d/A.form" then some (full (bytes "import _2\na"))
  else if p = bytes "d/B.form" then some (full (bytes "import _2\nb"))
  else if p = bytes "d/_2.form" then some (full [255])
  else none

-- Repeated requests and shared dependencies do not reopen accepted files.
-- The 255 byte is preserved. The root is not itself an identifier.
theorem shared : load tiny (bytes "d/R-1.form") = some
    [(ascii "R-1",ascii "import A\nimport B\nimport A\nr"), (ascii "A",ascii "import _2\na"),
      (ascii "B",ascii "import _2\nb"), (ascii "_2",[255])] := by decide +kernel

theorem bypass : load (fun _ => some (full [70])) (bytes "R.form") = some [([82],[70])] := by
  decide +kernel

theorem reject_names :
    guards [] (cursor []) [] = false ∧ guards [] (cursor []) (ascii "9a") = false ∧
    guards [] (cursor []) (ascii "A/B") = false ∧ guards [] (cursor []) (ascii "A.") = false ∧
    guards [] (cursor []) [65,0] = false ∧ guards [] (cursor []) [65,256] = false ∧
    guards [] (cursor []) (ascii "_Z9") = true := by decide +kernel

theorem reject_root : rootName (bytes ".form") = none ∧ rootName (bytes "d/.form") = none ∧
    rootName (bytes "a.FORM") = none ∧ rootName ([0] ++ bytes "a.form") = none := by
  decide +kernel

private def withA (o : Option HostFile.Read) : Observations := fun path =>
  if path = bytes "R.form" then some (full (bytes "import A"))
  else if path = bytes "A.form" then o else none

private def rejects (o : Option HostFile.Read) := (load (withA o) (bytes "R.form")).isNone

-- Missing, zero length, NUL, changed descriptor/size, short transfer, close
-- failure and a cycle from a successfully read sibling back to the root.
#guard [none,some (full []),some (full [65,0]),some { full [65] with descriptor := (0,0) },
  some { full [65] with size := 2 },some { full [65] with limit := 0 },
  some { full [65] with closed := false },some (full (bytes "import R"))].all rejects

-- One byte left to read, then two distinct terminator slots. With one less
-- slot the read limit is zero, despite nonzero aggregate space.
private def near (free left : Nat) : Cursor := { cursor [] with free, left }

theorem exact_space : limit (near 2497147 10) [65] = 1 ∧
    limit (near 2497148 10) [65] = 0 ∧ limit (near 400000 1) [65] = 1 ∧
    limit (cursor []) [65] = 131072 ∧ guards [] (near 400000 0) [65] = false := by decide +kernel

#guard guards [] (cursor []) (List.replicate 250 65)
#guard !guards [] (cursor []) (List.replicate 251 65)
#guard guards (List.replicate 4089 47) (cursor []) [65]
#guard !guards (List.replicate 4090 47) (cursor []) [65]

private def fixture : List (String × String) :=
  [("Nat",include_str "../Nat.form"), ("Core",include_str "../Core.form"),
   ("Order",include_str "../Order.form"), ("Equality",include_str "../Equality.form")]

private def live (p : Path) : Option HostFile.Read := do
  let (_,s) ← fixture.find? (fun f => bytes ("FormLang/" ++ f.1 ++ ".form") == p)
  some (full s.toUTF8.data.toList)

-- Two distinct batches: [Core,Order], then their shared dependency [Equality].
#guard load live (bytes "FormLang/Nat.form") ==
  some (fixture.map fun f => (ascii f.1,codes f.2.toUTF8.data.toList))
#guard (load (fun p => if p == bytes "FormLang/Equality.form" then none else live p)
  (bytes "FormLang/Nat.form")).isNone

end FormLang.Stage2.ProofInbox.Examples
