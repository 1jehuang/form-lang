import FormLang.Stage2.HostedDriverCode
import FormLang.Stage2.HostPortSafe

/-! Slot-specific notation for checked host paths. Only the label lookup
is automatic. Every dynamic load/store and addition is checked on the
state at that step, including the arguments at a service boundary. -/
namespace FormLang.Stage2.HostedDriver
open NamedControl

abbrev Mem := Nat → Nat
abbrev Event := HostPort.Event
abbrev Run := HostPort.SafePath B.entry
abbrev setReg := @HostPort.setReg 20
abbrev store := @HostPort.store 20
abbrev serve := @HostPort.serve 20

/-- Ordinary ELF handoff, with no reference comparison requested. At this
cut `mode` is overwritten before it is read. No initial exit status or
compiler result is presumed. -/
structure Normal (s : St) : Prop where
  out : s.regs R.out ≠ 0
  kind : s.regs R.kind = 0 ∨ s.regs R.kind = 1
  ref : s.regs R.ref = 0

namespace Run
variable {p q r : Code} {s t u : St} {l : Label} {a : Test 20} {x : NamedParse.Bytes}
  {i : Fin 20} {addr e : NamedScalar.Expr 20 true} {es fs : List Event}

theorem path (h : Run p s q t es) : HostPort.Path B.entry p s q t es := h.toPath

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
    (tail : Run p (HostedDriver.store s (addr.eval s) (e.eval s)) q t es) :
    Run (.scalar (.store addr e) :: p) s q t es := HostPort.SafePath.store off aok eok small tail

theorem port (hit : addr.eval s = 9999) (after : Nat → Nat) (aok : HostPort.SafeExpr addr s)
    (eok : HostPort.SafeExpr e s) (tail : Run p (serve s after) q t es) :
    Run (.scalar (.store addr e) :: p) s q t
      (⟨e.eval s, Isa.upd s.mem 9999 (e.eval s), after⟩ :: es) :=
  HostPort.SafePath.port hit after aok eok tail

/-- Literal-address variants keep computed-value obligations visible. -/
theorem slot {k : Fin (2^64)} (tail : Run p (HostedDriver.store s k.val (e.eval s)) q t es)
    (off : k.val ≠ 9999 := by exact of_decide_eq_true rfl)
    (fits : k.val < 33554432 := by exact of_decide_eq_true rfl)
    (safe : HostPort.SafeExpr e s := by exact True.intro) :
    Run (.scalar (.store (.lit k) e) :: p) s q t es := store off trivial safe fits tail

theorem call {cmd : Fin (2^64)} (after : Nat → Nat) (tail : Run p (serve s after) q t es) :
    Run (.scalar (.store (.lit 9999) (.lit cmd)) :: p) s q t
      (⟨cmd.val, Isa.upd s.mem 9999 cmd.val, after⟩ :: es) :=
  port rfl after trivial trivial tail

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
end FormLang.Stage2.HostedDriver
