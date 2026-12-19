import FormLang.Machine.Proc

namespace FormLang.Machine.Proc

/-- The neutral link language before assigning addresses. Procedures stay in
module order. Labels are private to the containing procedure, unlike calls. -/
inductive Line where
  | mark (name : String)
  | addr (dst : Nat) (symbol : String)
  | jump (toLabel : String)
  | branch (cond : Test) (x y : Val) (toLabel : String)
  | call (callee : String) (params : List Val) (dst : Option Nat)
  | plain (stmt : Stmt)
  deriving Repr, Inhabited, DecidableEq

structure Definition where
  name : String
  arity : Nat
  slots : Nat
  body : List Line
  deriving Repr, Inhabited

structure Module where
  functions : List Definition := []
  strings : List (String × Array UInt8) := [] -- logical contents, no trailing NUL
  spaces : List (String × Nat) := []
  deriving Repr, Inhabited

end FormLang.Machine.Proc
