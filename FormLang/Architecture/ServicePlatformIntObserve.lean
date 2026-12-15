import FormLang.Architecture.ServicePlatformIntRun

namespace FormLang.Architecture.ServicePlatformIntObserve
open Backend.X64 BootInterrupt
open Sys.X86Trap (St)

/-- Observations at the common label, not equality of the backing machines. -/
structure MatchAt (i : Bool) (x y : XSt) : Prop where
  regs : ∀ i, x.r i = y.r i
  df : x.df = y.df
  current : x.m.mem BootInterrupt.current = y.m.mem BootInterrupt.current
  stack : ∀ j, j < 7 → x.m.mem (BootInterrupt.frame i + 120 + 8*j) = y.m.mem (BootInterrupt.frame i + 120 + 8*j)
  live : decision x i = true ∧ decision y i = true

/-- Keep the literal address so `rw [m.stack _ hk]` matches in YieldMatch. -/
structure Match (x y : XSt) : Prop where
  regs : ∀ i, x.r i = y.r i
  df : x.df = y.df
  current : x.m.mem BootInterrupt.current = y.m.mem BootInterrupt.current
  stack : ∀ j, j < 7 → x.m.mem (0x10cfc8 + 8*j) = y.m.mem (0x10cfc8 + 8*j)
  live : decision x false = true ∧ decision y false = true

private theorem slots (i : Bool) (s s' : XSt) (t : Trap) (j : Nat) (h : j < 7) :
    (install s i t).m.mem (BootInterrupt.frame i + 120 + 8*j) =
    (install s' i t).m.mem (BootInterrupt.frame i + 120 + 8*j) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases this with h|h|h|h|h|h|h <;> subst j <;> simp +decide [install]

private theorem live {i : Bool} {x s : XSt} {u : St} (init : ServiceStart.Initial i u)
    (gf : Nat → Nat)
    (sp : x.r RSP = (BootInterrupt.frame i + 120))
    (stack : ∀ j, j < 7 → x.m.mem (BootInterrupt.frame i + 120 + 8*j) =
      (install s i (BootGate.trap .yield (ServiceStart.afterInt u) gf)).m.mem (BootInterrupt.frame i + 120 + 8*j)) :
    decision x i = true := by
  have vec : x.m.mem (BootInterrupt.frame i + 120) = 128 :=
    (stack 0 (by decide)).trans (by
      cases i <;> simp +decide [install,BootGate.trap,BootGate.vector,ServiceStart.afterInt])
  have ss : x.m.mem (BootInterrupt.frame i + 120 + 48) = u.ss :=
    (stack 6 (by decide)).trans (by
      cases i <;> simp +decide [install,BootGate.trap,BootGate.vector,ServiceStart.afterInt])
  have rsp : x.m.mem (BootInterrupt.frame i + 120 + 40) = 8*u.rsp :=
    (stack 5 (by decide)).trans (by
      cases i <;> simp +decide [install,BootGate.trap,BootGate.vector,ServiceStart.afterInt])
  have ip : x.m.mem (BootInterrupt.frame i + 120 + 16) = u.rip + 2 :=
    (stack 2 (by decide)).trans (by
      cases i <;> simp +decide [install,BootGate.trap,BootGate.vector,ServiceStart.afterInt])
  unfold decision
  rw [sp,vec,ss,rsp,ip,init.ss,init.sp,init.pc]
  rfl

theorem compare_at (i : Bool) {s z w y s' : XSt} {u : St} {gf : Nat → Nat} {b : ByteArray}
    (init : ServiceStart.Initial i u) (top : 8*u.rsp0 = BootPair.token i + 16384)
    (cert : PairedImage.accept b = true) (regs : w.m.reg = z.m.reg) (df : w.df = z.df)
    (mem : ∀ a, a%8 = 0 → w.m.mem a = z.m.mem a)
    (source : BootIDT.invoke b 128 true s i (ServiceStart.afterInt u) gf = some y)
    (actual : BootIDT.invoke b 128 true s' i (ServiceStart.afterInt u) gf = some z) :
    MatchAt i w y := by
  have path (v : XSt) := (BootIDT.delivers cert .yield v i (ServiceStart.afterInt u) gf).trans
    (BootGate.run_correct (i := i) (u := ServiceStart.afterInt u) cert init.cs top v .yield gf)
  have ey := Option.some.inj (source.symm.trans (path s))
  have ez := Option.some.inj (actual.symm.trans (path s'))
  subst y z
  let t := BootGate.trap .yield (ServiceStart.afterInt u) gf
  have aligned : (BootInterrupt.frame i + 120) % 8 = 0 := by cases i <;> decide
  have stack (j : Nat) (h : j < 7) :=
    (mem (BootInterrupt.frame i + 120 + 8*j) (by omega)).trans (slots i s' s t j h)
  refine ⟨fun i => congrFun regs i, df, (mem current (by decide)).trans ?_, stack, ?_, ?_⟩
  · simp [install,current]
  · exact live (s := s) init gf (congrFun regs RSP) stack
  · exact live (s := s) init gf rfl (fun _ _ => rfl)

theorem compare {s z w y s' : XSt} {u : St} {gf : Nat → Nat} {b : ByteArray}
    (init : ServiceStart.Initial false u) (top : 8*u.rsp0 = 0x10d000)
    (cert : PairedImage.accept b = true) (regs : w.m.reg = z.m.reg) (df : w.df = z.df)
    (mem : ∀ a, a%8 = 0 → w.m.mem a = z.m.mem a)
    (source : BootIDT.invoke b 128 true s false (ServiceStart.afterInt u) gf = some y)
    (actual : BootIDT.invoke b 128 true s' false (ServiceStart.afterInt u) gf = some z) :
    Match w y :=
  let m := compare_at false init top cert regs df mem source actual
  ⟨m.regs, m.df, m.current, m.stack, m.live⟩

end FormLang.Architecture.ServicePlatformIntObserve
