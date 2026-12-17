import FormLang.Stage2.HostedProofCode
import FormLang.Stage2.HostPortSafe

/-! Slot-specific notation for checked host paths. Only the label lookup
is automatic. Every dynamic load/store and addition is checked on the
state at that step, including the arguments at a service boundary. -/
namespace FormLang.Stage2.HostedProof
open NamedControl

abbrev Event := HostPort.Event
abbrev Run := HostPort.SafePath B.entry
abbrev setReg := @HostPort.setReg 22
abbrev store := @HostPort.store 22
abbrev serve := @HostPort.serve 22

namespace Run
variable {p q r : Code} {s t u : St} {l : Label} {a : Test 22} {x : NamedParse.Bytes}
  {i : Fin 22} {addr e : NamedScalar.Expr 22 true} {es fs : List Event}

theorem refl : Run p s p s [] := HostPort.SafePath.refl

theorem trans (head : Run p s q t es) (tail : Run q t r u fs) : Run p s r u (es ++ fs) :=
  HostPort.SafePath.trans head tail

theorem thenSilent (head : Run p s q t es) (tail : Run q t r u []) : Run p s r u es :=
  HostPort.SafePath.thenSilent head tail

theorem silentThen (head : Run p s q t []) (tail : Run q t r u es) : Run p s r u es :=
  trans head tail

theorem assign (eok : HostPort.SafeExpr e s) (tail : Run p (setReg s i (e.eval s)) q t es) :
    Run (.scalar (.assign i e) :: p) s q t es := HostPort.SafePath.assign eok tail

theorem store (off : addr.eval s ≠ 9999) (aok : HostPort.SafeExpr addr s)
    (eok : HostPort.SafeExpr e s) (small : addr.eval s < 33554432)
    (tail : Run p (HostedProof.store s (addr.eval s) (e.eval s)) q t es) :
    Run (.scalar (.store addr e) :: p) s q t es := HostPort.SafePath.store off aok eok small tail

theorem port (hit : addr.eval s = 9999) (after : Nat → Nat) (aok : HostPort.SafeExpr addr s)
    (eok : HostPort.SafeExpr e s) (tail : Run p (serve s after) q t es) :
    Run (.scalar (.store addr e) :: p) s q t
      (⟨e.eval s, Isa.upd s.mem 9999 (e.eval s), after⟩ :: es) :=
  HostPort.SafePath.port hit after aok eok tail

theorem label (tail : Run p s q t es) : Run (.label x :: p) s q t es :=
  HostPort.SafePath.label tail

theorem jump (tail : Run l.cursor s q t es) : Run (.jump l.bytes :: p) s q t es :=
  HostPort.SafePath.jump l.anchor tail

theorem yes (hit : a.holds s = true) (left : HostPort.SafeExpr a.lhs s)
    (right : HostPort.SafeExpr a.rhs s) (tail : Run l.cursor s q t es) :
    Run (.branch a l.bytes :: p) s q t es := HostPort.SafePath.yes l.anchor hit left right tail

theorem no (miss : a.holds s = false) (left : HostPort.SafeExpr a.lhs s)
    (right : HostPort.SafeExpr a.rhs s) (tail : Run p s q t es) :
    Run (.branch a x :: p) s q t es := HostPort.SafePath.no miss left right tail

end Run
end FormLang.Stage2.HostedProof
