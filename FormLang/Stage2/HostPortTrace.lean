import FormLang.Stage2.HostPortSafe
import FormLang.Backend.Rv64Proof

/-!
# Ordered Form ISA executions

Every row uses `Isa.fetch` on the original code. The sole extra rule is a
word store to the command port, whose memory result is observed *before*
replacing the memory by the reply. There is no plain rule at that address.
`checked` controls only the dynamic safety proof, never the successor.
-/
namespace FormLang.Stage2.HostPort
open Isa (Instr MSt Basic fetch stepI CodeAt)
open Backend.Rv64 (Safe)

def Silent : Instr → MSt → Prop
  | .basic (.st a _), s => s.regs a ≠ 9999
  | _, _ => True

def Ordinary (checked : Bool) (i : Instr) (s : MSt) : Prop :=
  Silent i s ∧ (checked = true → Safe 33554432 i s)

inductive Trace (checked : Bool) (code : List Instr) :
    Int → MSt → Int → MSt → List Event → Prop where
  | refl {pc s} : Trace checked code pc s pc s []
  | step {pc s i dst t es} (get : fetch code pc = some i) (ok : Ordinary checked i s)
      (tail : Trace checked code (stepI i pc s).1 (stepI i pc s).2.1 dst t es) :
      Trace checked code pc s dst t es
  | port {pc s a b dst t es} (get : fetch code pc = some (.basic (.st a b)))
      (hit : s.regs a = 9999) (after : Nat → Nat)
      (tail : Trace checked code (pc+1) {s with mem := after} dst t es) :
      Trace checked code pc s dst t (⟨s.regs b, Isa.upd s.mem 9999 (s.regs b), after⟩ :: es)

/-- An alternative to source-level checks: bound exactly the dynamic
addresses and ADDs reachable with the given sequence of replies. This is
not a termination, control-flow or successful-service premise. -/
def ReachableSafe (code : List Instr) (pc : Int) (s : MSt) (es : List Event) : Prop :=
  ∀ {j u pre rest i}, es = pre ++ rest → Trace false code pc s j u pre →
    fetch code j = some i → Safe 33554432 i u

variable {checked : Bool} {code : List Instr} {pc j dst pc' j' : Int}
  {s u t : MSt} {es fs : List Event} {i : Instr}

namespace Trace

theorem cast (path : Trace checked code pc s j u es) (left : pc = pc') (right : j = j') :
    Trace checked code pc' s j' u es := by subst pc' j'; exact path

theorem trans (head : Trace checked code pc s j u es) (tail : Trace checked code j u dst t fs) :
    Trace checked code pc s dst t (es ++ fs) := by
  induction head with
  | refl => exact tail
  | step get ok _ ih => exact .step get ok (ih tail)
  | port get hit after _ ih => exact .port get hit after (ih tail)

theorem one (atPC : CodeAt code pc [i]) (ok : Ordinary checked i s) :
    Trace checked code pc s (stepI i pc s).1 (stepI i pc s).2.1 [] :=
  .step atPC.one ok .refl

theorem check (path : Trace false code pc s j u es) (safe : ReachableSafe code pc s es) :
    Trace true code pc s j u es := by
  induction path with
  | refl => exact .refl
  | step get ok _ ih =>
    refine .step get ⟨ok.1, fun _ => safe (pre := []) rfl .refl get⟩ (ih ?_)
    exact fun eq h f => safe eq (.step get ok h) f
  | port get hit after _ ih =>
    refine .port get hit after (ih ?_)
    intro j u pre rest i eq h f
    exact safe (pre := _ :: pre) (rest := rest) (congrArg (_ :: ·) eq) (.port get hit after h) f

theorem forget (path : Trace checked code pc s j u es) : Trace false code pc s j u es := by
  induction path with
  | refl => exact .refl
  | step get ok _ ih => exact .step get ⟨ok.1,by simp⟩ ih
  | port get hit after _ ih => exact .port get hit after ih

end Trace

/-- Ordinary straight-line blocks. Prefixes check their own actual operands.
The store at the end of a named store is handled separately. -/
def Straight (checked : Bool) : List Basic → MSt → Prop
  | [], _ => True
  | b :: bs, s => Ordinary checked (.basic b) s ∧ Straight checked bs (Isa.execB b s)

namespace Straight
open NamedScalar (run)
variable {xs ys : List Basic}

theorem append (left : Straight checked xs s) (right : Straight checked ys (run xs s)) :
    Straight checked (xs ++ ys) s := by
  induction xs generalizing s with
  | nil => exact right
  | cons b bs ih => exact ⟨left.1, ih left.2 right⟩

theorem trace (ok : Straight checked xs s) (placed : CodeAt code pc (xs.map Instr.basic)) :
    Trace checked code pc s (pc + (xs.map Instr.basic).length) (run xs s) [] := by
  induction xs generalizing s pc with
  | nil => simp only [List.map_nil, List.length_nil, Int.natCast_zero, Int.add_zero]; exact .refl
  | cons b bs ih =>
    change CodeAt code pc ([.basic b] ++ bs.map Instr.basic) at placed
    refine .step placed.left.one ok.1 ?_
    exact (ih ok.2 placed.right).cast rfl (by simp; omega)

end Straight
end FormLang.Stage2.HostPort
