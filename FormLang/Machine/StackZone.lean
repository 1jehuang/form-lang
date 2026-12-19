import FormLang.Machine.RankStep
import FormLang.Machine.CallMiss

/-! The 1,800-byte static price plus four 336-byte surcharges. The trap
    entry leaves another 176 bytes for the packed user frame. These bounds
    are model addresses, not a claim about an arbitrary interrupt stack. -/
namespace FormLang.Machine.StackZone
open Proc Supervisor Session

def In (g : Frame) := 0x16cf50 ≤ g.sp.toNat + 3144 ∧ g.sp.toNat ≤ 0x16d000

def Room (g : Frame) : Stmt → Prop
  | .enter _ n => 0x16cf50 + 8 + (frameSize n).toNat ≤ g.sp.toNat + 3144
  | .leave _ => g.sp.toNat ≤ g.bp.toNat ∧ g.bp.toNat + 16 ≤ 0x16d000
  | _ => True

/-- Check the SP before and after each non-control instruction, including
    an unsuccessful instruction's pre-state, with no assumption of success. -/
def Along (t : CPU) : List Ins → Prop
  | [] => In t.f
  | i :: is => In t.f ∧ ∀ u, i.exec t = some u → Along u is

def Bounded (t : State Native) := ∀ p, t.out.next = .inside p → In p.2.f

end FormLang.Machine.StackZone
