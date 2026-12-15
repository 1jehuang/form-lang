import FormLang.Architecture.ServicePlatformIntRun

namespace FormLang.Architecture.ServicePlatformIntObserve
open Backend.X64 BootInterrupt
open Sys.X86Trap (St)

/-- Observations at the common label, not equality of the backing machines. -/
structure Match (x y : XSt) : Prop where
  regs : ∀ i, x.r i = y.r i
  df : x.df = y.df
  current : x.m.mem BootInterrupt.current = y.m.mem BootInterrupt.current
  stack : ∀ j, j < 7 → x.m.mem (0x10cfc8 + 8*j) = y.m.mem (0x10cfc8 + 8*j)
  live : decision x false = true ∧ decision y false = true

private theorem base : BootInterrupt.frame false = 0x10cf50 := by decide

private theorem slots (s s' : XSt) (t : Trap) (j : Nat) (h : j < 7) :
    (install s false t).m.mem (0x10cfc8 + 8*j) =
    (install s' false t).m.mem (0x10cfc8 + 8*j) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  simp only [install,base,current]
  rcases this with h|h|h|h|h|h|h <;> subst j <;> simp +decide

private theorem live {x s : XSt} {u : St} (init : ServiceStart.Initial false u)
    (gf : Nat → Nat)
    (sp : x.r RSP = 0x10cfc8)
    (stack : ∀ j, j < 7 → x.m.mem (0x10cfc8 + 8*j) =
      (install s false (BootGate.trap .yield (ServiceStart.afterInt u) gf)).m.mem (0x10cfc8 + 8*j)) :
    decision x false = true := by
  have vec : x.m.mem 0x10cfc8 = 128 := by
    simpa [install,base,current,BootGate.trap,BootGate.vector,ServiceStart.afterInt] using stack 0 (by decide)
  have ss : x.m.mem (0x10cfc8+48) = u.ss := by
    simpa [install,base,current,BootGate.trap,BootGate.vector,ServiceStart.afterInt] using stack 6 (by decide)
  have rsp : x.m.mem (0x10cfc8+40) = 8*u.rsp := by
    simpa [install,base,current,BootGate.trap,BootGate.vector,ServiceStart.afterInt] using stack 5 (by decide)
  have ip : x.m.mem (0x10cfc8+16) = u.rip + 2 := by
    simpa [install,base,current,BootGate.trap,BootGate.vector,ServiceStart.afterInt] using stack 2 (by decide)
  unfold decision
  rw [sp,vec,ss,rsp,ip,init.ss,init.sp,init.pc]
  rfl

theorem compare {s z w y s' : XSt} {u : St} {gf : Nat → Nat} {b : ByteArray}
    (init : ServiceStart.Initial false u) (top : 8*u.rsp0 = 0x10d000)
    (cert : PairedImage.accept b = true) (regs : w.m.reg = z.m.reg) (df : w.df = z.df)
    (mem : ∀ a, a%8 = 0 → w.m.mem a = z.m.mem a)
    (source : BootIDT.invoke b 128 true s false (ServiceStart.afterInt u) gf = some y)
    (actual : BootIDT.invoke b 128 true s' false (ServiceStart.afterInt u) gf = some z) :
    Match w y := by
  have path (v : XSt) := (BootIDT.delivers cert .yield v false (ServiceStart.afterInt u) gf).trans
    (BootGate.run_correct (i := false) (u := ServiceStart.afterInt u) cert init.cs top v .yield gf)
  have ey := Option.some.inj (source.symm.trans (path s))
  have ez := Option.some.inj (actual.symm.trans (path s'))
  subst y z
  let t := BootGate.trap .yield (ServiceStart.afterInt u) gf
  have stack (j : Nat) (h : j < 7) := (mem (0x10cfc8 + 8*j) (by omega)).trans (slots s' s t j h)
  refine ⟨fun i => congrFun regs i, df, (mem current (by decide)).trans ?_, stack, ?_, ?_⟩
  · simp [install,current]
  · exact live (s := s) init gf (congrFun regs RSP) stack
  · exact live (s := s) init gf rfl (fun _ _ => rfl)

end FormLang.Architecture.ServicePlatformIntObserve
