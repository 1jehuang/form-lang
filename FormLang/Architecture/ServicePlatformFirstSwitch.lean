import FormLang.Architecture.BootTSS

namespace FormLang.Architecture.ServicePlatformFirstSwitch
open Backend.X64

def select (x : XSt) (job : Nat) : XSt := x.set 0 job

def switch (x : XSt) (root : Nat) : XSt :=
  let y := x.set 1 root
  { y with m := (X86.step (.movCr3 1) y.m).1 }

def stack (x : XSt) (add : Nat) : XSt := x.set RSP (x.r 0 + add)

/-- Natural subtraction for the pinned stack adjustment, not wrapping SUB. -/
def lower (x : XSt) (n : Nat) : XSt :=
  { x.set RSP (x.r RSP - n) with
    cf := decide (x.r RSP < n), zf := decide (x.r RSP = n) }

structure Switched (x y : XSt) : Prop where
  job : y.r 0 = 0x109000
  loaded : y.r 1 = 0x103000
  root : y.m.cr3 = 0x103000
  tlb : y.m.tlb = X86.invPcid x.m.tlb 0
  psc : y.m.psc = X86.pscInv x.m.psc 0
  sp : y.r RSP = BootInterrupt.frame false
  flags : y.cf = false ∧ y.zf = false ∧ y.df = x.df
  regs : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ RSP → y.r i = x.r i

theorem switched (x : XSt) :
    Switched x (lower (stack (switch (select x 0x109000) 0x103000) 16384) 176) := by
  constructor
  case regs =>
    intro i h0 h1 hsp
    simp only [lower, stack, switch, select, XSt.r, XSt.set, X86.step, X86.upd,
      ite_eq_right hsp, ite_eq_right h1, ite_eq_right h0]
  case sp =>
    rw [show BootInterrupt.frame false = 0x10cf50 by rfl]
    simp [lower, stack, switch, select, XSt.r, XSt.set, X86.step, X86.upd, RSP]
  all_goals simp [lower, stack, switch, select, XSt.r, XSt.set, X86.step, X86.upd, RSP]

end FormLang.Architecture.ServicePlatformFirstSwitch
