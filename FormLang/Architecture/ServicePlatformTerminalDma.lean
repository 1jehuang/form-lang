import FormLang.Architecture.ServicePlatformTerminalRun

namespace FormLang.Architecture.ServicePlatformTerminalDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformInitBytes (byte)
open ServicePlatformDma

/-- The busy DMA transcript and readback survive through the terminal OUT
on the same launch, with the ready UART's exact instruction count. -/
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat)
      (r : ServicePlatformFinalRun.End) (u : BootSerialReturn.S),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      ServicePlatformFinal.Complete ram x scratch gf ServiceResume.silent p k 119
        (Example.busy (k+48)) Example.last .b r ∧
      ServicePlatformDone.Report p 119 r u ∧
      ServicePlatformTerminalRun.run ram scratch gf (fun _ => 0x20) (Example.busy (k+48))
        Example.last .b 60 871 62 872 218 = some (u, Example.transcript (k+48)) ∧
      byte u.x 0x800000 = 0xa5 ∧ u.reads = 119 ∧
      ServicePlatformFinal.total k p.a.m p.d.m + 218 = k+24817 := by
  obtain ⟨zero,p,x,k,j,r,start,c,run,replies,value,obs⟩ :=
    ServicePlatformFinalDma.witness initial scratch gf
  rw [c.observed] at obs
  have cursor : j = 119 := congrArg (fun t => t.2.2) (Option.some.inj obs)
  subst j
  obtain ⟨u,d⟩ := ServicePlatformDone.execute c BootSerialReturn.within_ready
  have fuel : ServicePlatformDone.fuel p 119 = 218 := Nat.le_antisymm d.bounds.2 d.bounds.1
  refine ⟨zero,p,x,k,r,u,start,c,d,?_,(d.frame.byte_eq _ (by decide)).trans value,d.reads,?_⟩
  · rw [ServicePlatformTerminalRun.run,run]
    simp only [Option.bind_eq_bind,Option.bind_some,d.exact,fuel,↓reduceIte,replies]
    rfl
  · rw [← fuel]
    exact ServicePlatformDonePrice.ready c start d.price

#print axioms witness
end FormLang.Architecture.ServicePlatformTerminalDma
