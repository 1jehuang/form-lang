import FormLang.Architecture.ServicePilotTickRestore

namespace FormLang.Architecture.ServicePilotTickUser
open Backend.X64
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)

/-- Use the linked machine for memory and translation state, never for user
registers. The shim converts stack slots to bytes and decodes DF. -/
def user (t : X86.MSt) (v : St) : XSt :=
  Guest.Shim.resume {
    m := { t with reg := fun _ => 0 }
    cf := decide (v.rflags % 2 = 1)
    zf := decide (v.rflags / 64 % 2 = 1) } v

structure Agrees (y x : XSt) : Prop where
  regs : ∀ i, i < 16 → x.r i = y.r i
  cf : x.cf = y.cf
  zf : x.zf = y.zf
  df : x.df = y.df

private theorem covered : ∀ i : Fin 16, i.val ≠ RSP → i.val ∈ BootInterrupt.regs := by decide

theorem restored {y pc post scratch v} (t : X86.MSt)
    (r : ServicePilotTickRestore.Restored y pc post scratch v) : Agrees y (user t v) := by
  have bits : decide (v.rflags % 2 = 1) = y.cf ∧
      decide (v.rflags / 64 % 2 = 1) = y.zf ∧ decide (v.rflags / 1024 % 2 = 1) = y.df := by
    rw [r.rflags, ServicePilotRetirement.flags]
    cases y.cf <;> cases y.zf <;> cases y.df <;> decide
  refine ⟨?_, bits.1, bits.2.1, bits.2.2⟩
  intro i hi
  by_cases sp : i = RSP
  · subst i
    exact r.rsp
  · simpa only [user, Guest.Shim.resume, XSt.r, ite_eq_right sp, ite_eq_left hi] using
      r.gpr i (covered ⟨i, hi⟩ sp)

theorem ready {t} (h : BootCacheWalk.Ready pilot .a t) (v : St) :
    BootCacheWalk.Ready pilot .a (user t v).m :=
  ⟨⟨h.live.certified, h.live.tables, h.live.activeRoot⟩, h.psc,
    ⟨h.tlb.globals, h.tlb.localFrame⟩, h.user⟩

example (t : X86.MSt) (v : St) : (user t v).m.mem = t.mem := rfl
example (t : X86.MSt) (v : St) : (user t v).m.cr3 = t.cr3 := rfl

#print axioms restored
#print axioms ready
end FormLang.Architecture.ServicePilotTickUser
