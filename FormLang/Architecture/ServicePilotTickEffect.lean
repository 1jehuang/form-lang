import FormLang.Architecture.ServicePilotTickAccess
import FormLang.Architecture.ServicePilotTickMemory

/-! The observable effects needed for one paired Invoke instruction. A/D
changes are allowed in either machine. The only other changed cells must
be private to A and contain the very same new word. -/
namespace FormLang.Architecture.ServicePilotTickEffect
open Backend.X64 Sys.KBootPages
open BootCacheWalk (Ready)
open ServicePilotWitnessElf (pilot)
open ServicePilotDeliveredAD (OffTables)
open ServicePilotTickUser (Agrees)
open ServicePilotTickPages (Valid)

structure Effect (y x z w : XSt) : Prop where
  agrees : Agrees z w
  ready : Ready pilot .a w.m
  valid : Valid w.m.tlb
  key : w.m.pkru = x.m.pkru
  memory : ∀ a, OffTables a →
    (w.m.mem a = x.m.mem a ∧ z.m.mem a = y.m.mem a) ∨
    (privateByte .a a ∧ w.m.mem a = z.m.mem a)

variable {x y : XSt}

theorem set {d : Nat} {a b : Nat} (r : Agrees y x) (eq : b = a) :
    Agrees (y.set d a) (x.set d b) := by
  subst b
  refine ⟨?_, r.cf, r.zf, r.df⟩
  intro j hj
  simp only [XSt.set, XSt.r, X86.upd]
  split
  · rfl
  · exact r.regs j hj

theorem off {a : Nat} {t : Tenant} (p : privateByte t a) : OffTables a := by
  intro v
  cases t <;> cases v <;> simp only [privateByte, ServicePilotDenied.TableByte, root] at * <;> omega

end FormLang.Architecture.ServicePilotTickEffect
