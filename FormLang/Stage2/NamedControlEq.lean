import FormLang.Stage2.NamedControlParse

/-! A single decision procedure for comparing parsed named programs to
resolved instruction listings. All guest-source checks share the same
instances so their theorems can be imported into a single environment. -/
namespace FormLang.Stage2
open NamedControl NamedScalar

deriving instance DecidableEq for Op, Expr, Line, Test, Cmd, Program

end FormLang.Stage2
