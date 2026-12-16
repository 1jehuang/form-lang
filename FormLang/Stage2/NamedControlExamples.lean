import FormLang.Stage2.NamedControl

/-!
# Named control regressions

The examples on syntax below reduce in the kernel. The byte-level `#guard`
checks are executable observations only. They are not dependencies of the
proofs. The same byte fixtures were also run through the raw RV64 register
assembler, starting from `bootstrap/registers-seed.form`.
-/
namespace FormLang.Stage2.NamedControl.Regression
open Isa
open NamedParse (Bytes)

-- The direct jump is from row 3, not row 0 or 4. The second definition
-- is at the end and the other jump reaches the very first row.
example : (lower ([.label [120], .branch ⟨.reg 0, .le, .reg 1⟩ [121],
    .scalar (.assign 0 (.reg 0)), .jump [120], .label [121]] : List (Cmd 2))).map assemble =
    some [2,2,0,1, 6,2,0,2, 7,0,2,0, 7,0,4,0, 0,2,0,0, 1,0,0,2, 7,1,6,0] := by rfl

-- One scratch slot suffices for an ordered test of two bare names, but
-- not equality or an ordered comparison with a literal.
private def full (c : Cmp) (rhs : NamedScalar.Expr 26 true) : List (Cmd 26) :=
  [.branch ⟨.reg 0, c, rhs⟩ [101], .label [101]]

example : (lower (full .lt (.reg 1))).map assemble =
    some [2,26,1,0, 6,26,0,2, 7,0,1,0] := by rfl
example : lower (full .eq (.reg 1)) = none := by rfl
example : lower (full .lt (.lit 1)) = none := by rfl

private def ascii (s : String) : Bytes := s.toUTF8.data.toList.map UInt8.toNat

#guard translate (ascii "registers x\nx:\ngoto x") == some (ascii "A 1\n7 0 0 0")
#guard translate (ascii "registers x y\nstart:\nif x<=y goto end\nx=x\ngoto start\nend:") ==
  some (ascii "A 7\n2 2 0 1\n6 2 0 2\n7 0 2 0\n7 0 4 0\n0 2 0 0\n1 0 0 2\n7 1 6 0")
#guard (compile (ascii "registers x y\nif:\nif x!=y goto if")).map assemble ==
  some [2,2,0,1, 2,3,1,0, 1,2,2,3, 6,2,0,2, 7,1,4,0]
#guard (compile (ascii "registers x\nvectors:\ngoto goto\ngoto:\nif [x]<1 goto vectors")).map assemble ==
  some [7,0,1,0, 3,1,0,0, 0,2,1,0, 2,3,2,1, 6,3,0,2, 7,1,5,0]

#guard ["x:\nx:\ngoto x", "if x<x goto missing", "goto end\ngoto missing\nend:", "x:\nif:",
    "x:\nx=1\nif[x]<1 goto x", "x:\nx=1\nif x ! = y goto x", "x:\nx=1\nif x>1goto x",
    "x:\nx=1\nY :"].all fun line => (compile (ascii ("registers x y\n" ++ line))).isNone

-- Compare all 1831 rows of the assembler's own named source, not a hash.
#guard translate (ascii (include_str "../../bootstrap/registers.form")) ==
  some (ascii (include_str "../../bootstrap/registers-seed.form"))

end FormLang.Stage2.NamedControl.Regression
