import FormLang.Stage2.HostPortSafe
import FormLang.Stage2.HostedFileCode

/-! Paths within the one verified slot 20 program. Include safety for every
*reached* addition, load and store, and use the actual named register state
on both sides of a host call. No event can invent a register or a jump. -/
namespace FormLang.Stage2.HostedFile
open NamedControl HostPort

abbrev Mem := Nat → Nat

def Run (p : Cursor) (s : St) (q : Cursor) (t : St) (es : List Event) : Prop :=
  SafePath B.entry p s q t es

namespace Run
variable {p q r : Cursor} {s t u : St} {l : Label} {a : Test 21} {x : NamedParse.Bytes}
  {i : Fin 21} {addr e : NamedScalar.Expr 21 true} {es fs : List Event}

theorem path (h : Run p s q t es) : HostPort.Path B.entry p s q t es := SafePath.toPath h

theorem refl : Run p s p s [] := SafePath.refl

theorem trans (first : Run p s q t es) (next : Run q t r u fs) : Run p s r u (es ++ fs) :=
  SafePath.trans first next

theorem thenSilent (first : Run p s q t es) (next : Run q t r u []) : Run p s r u es :=
  SafePath.thenSilent first next

theorem assign' (safe : SafeExpr e s) (tail : Run p (setReg s i (e.eval s)) q t es) :
    Run (.scalar (.assign i e) :: p) s q t es := SafePath.assign safe tail

theorem store' (off : addr.eval s ≠ 9999)
    (safe : SafeExpr addr s ∧ SafeExpr e s ∧ addr.eval s < 33554432)
    (tail : Run p (HostPort.store s (addr.eval s) (e.eval s)) q t es) :
    Run (.scalar (.store addr e) :: p) s q t es :=
  SafePath.store off safe.1 safe.2.1 safe.2.2 tail

theorem label (tail : Run p s q t es) : Run (.label x :: p) s q t es := SafePath.label tail

theorem jump (tail : Run l.cursor s q t es) : Run (.jump l.bytes :: p) s q t es :=
  SafePath.jump l.anchor tail

theorem yes' (hit : a.holds s = true) (safe : SafeExpr a.lhs s ∧ SafeExpr a.rhs s)
    (tail : Run l.cursor s q t es) : Run (.branch a l.bytes :: p) s q t es :=
  SafePath.yes l.anchor hit safe.1 safe.2 tail

theorem no' (miss : a.holds s = false) (safe : SafeExpr a.lhs s ∧ SafeExpr a.rhs s)
    (tail : Run p s q t es) : Run (.branch a x :: p) s q t es :=
  SafePath.no miss safe.1 safe.2 tail

/- Literal addresses and plain register accesses have no dynamic obligations.
For computed addresses and additions use the explicit versions above. -/
macro "hostedFileStaticSite" : tactic =>
  `(tactic| repeat' first | exact True.intro | apply And.intro | exact of_decide_eq_true rfl)

theorem assign (tail : Run p (setReg s i (e.eval s)) q t es) (safe : SafeExpr e s := by hostedFileStaticSite) :
    Run (.scalar (.assign i e) :: p) s q t es := assign' safe tail

theorem store (off : addr.eval s ≠ 9999)
    (tail : Run p (HostPort.store s (addr.eval s) (e.eval s)) q t es)
    (safe : SafeExpr addr s ∧ SafeExpr e s ∧ addr.eval s < 33554432 := by hostedFileStaticSite) :
    Run (.scalar (.store addr e) :: p) s q t es := store' off safe tail

theorem slot {k : Fin (2^64)} (tail : Run p (HostPort.store s k.val (e.eval s)) q t es)
    (off : k.val ≠ 9999 := by exact of_decide_eq_true rfl)
    (fits : k.val < 33554432 := by exact of_decide_eq_true rfl)
    (safe : SafeExpr e s := by exact True.intro) :
    Run (.scalar (.store (.lit k) e) :: p) s q t es := store' off ⟨trivial,safe,fits⟩ tail

theorem port {cmd : Fin (2^64)} (after : Mem) (tail : Run p (serve s after) q t es) :
    Run (.scalar (.store (.lit 9999) (.lit cmd)) :: p) s q t
      (⟨cmd.val, Isa.upd s.mem 9999 cmd.val, after⟩ :: es) :=
  SafePath.port rfl after trivial trivial tail

theorem yes (hit : a.holds s = true) (tail : Run l.cursor s q t es)
    (safe : SafeExpr a.lhs s ∧ SafeExpr a.rhs s := by hostedFileStaticSite) :
    Run (.branch a l.bytes :: p) s q t es := yes' hit safe tail

theorem no (miss : a.holds s = false) (tail : Run p s q t es)
    (safe : SafeExpr a.lhs s ∧ SafeExpr a.rhs s := by hostedFileStaticSite) :
    Run (.branch a x :: p) s q t es := no' miss safe tail

end Run
end FormLang.Stage2.HostedFile
