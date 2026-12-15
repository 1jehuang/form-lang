import FormLang.Architecture.ServicePlatformOnlineRows
import FormLang.Architecture.ServicePlatformOnlinePrior
import FormLang.Architecture.ServicePlatformOnlineBudget
import FormLang.Architecture.ServicePlatformReplay

/-! Stop on the live debug OUT and return the unused instruction budget. -/
namespace FormLang.Architecture.ServicePlatformOnlineRaw
open Hardware
open BootSerialReturn (S)
open ServicePlatformBootRun (World Valid)
open ServicePlatformFinalRun (End)
open ServicePlatformBootRun (controls result)

def conclude (w : World) (ip fuel : Nat) : Option ((S × List ServiceDma.Reply) × Nat) := do
  let p ← ServicePlatformOnlineRows.rows w ip fuel
  let out ← ServicePlatformOnlineDone.finish w.lsr p.2 (ServicePlatformDoneLive.start p.1)
  return ((out.1,p.1.replies),out.2)

/-- Only a reachable endpoint has a unique successful DONE cut. No assumption
about instruction bytes in arbitrary states is required. -/
theorem concluded {w fuel u rs left} (v : Valid w) :
    conclude w 0x100049 fuel = some ((u,rs),left) ↔
    ∃ n l i, ServicePlatformReplayTerminal.terminal w.start.1 w.scratch w.gf w.lsr w.s w.last w.t
      60 n 62 l i 0x100049 = some (u,rs) ∧ fuel = 1671 + (n+l+i) + left := by
  simp only [conclude, ServicePlatformReplayTerminal.terminal, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r,f⟩,rows,⟨a,b⟩,out,⟨rfl,rfl⟩,rfl⟩
    obtain ⟨n,l,p,h⟩ := ServicePlatformOnlineRows.exact.mp rows
    obtain ⟨i,e,q⟩ := ServicePlatformOnlineDone.sound out
    exact ⟨n,l,i,⟨r,p,_,q,rfl,rfl⟩,by omega⟩
  · rintro ⟨n,l,i,⟨r,p,a,q,rfl,rfl⟩,h⟩
    refine ⟨(r,i+left),ServicePlatformOnlineRows.exact.mpr ⟨n,l,p,by omega⟩,(a,left),?_,⟨rfl,rfl⟩,rfl⟩
    exact ServicePlatformOnlineDone.hit q (ServicePlatformOnlinePrior.prior v p q) left

def raw (w : World) (fuel : Nat) : Option ((S × List ServiceDma.Reply) × Nat) :=
  if ServicePlatformBootImage.accepts w.file then
    let d := w.start
    (ServiceModeSwitch.run (ServiceLoader.block d.1 w.mode.ip 57) w.mode).bind fun c =>
      if controls c then (conclude w c.ip fuel).map (fun a => (result d.2 a.1,a.2)) else none
  else none

private theorem valid {w fuel u rs left} (v : Valid w) :
    raw w fuel = some ((u,rs),left) ↔
    ∃ n l i, ServicePlatformBootRun.raw w 60 n 62 l i = some (u,rs) ∧
      fuel = 1671 + (n+l+i) + left := by
  obtain ⟨c,e⟩ := ServicePlatform.enter v.handoff v.2
  have a := e.controls
  have ok : controls c = true := by
    rw [controls,a.gdtrSource,a.cr4,a.cr3,a.cs,a.lme,a.nxe,a.pg,a.wp,a.ts,a.interrupts,a.direction]
    rfl
  simp only [← ServicePlatformReplay.raw_eq, raw, ServicePlatformReplay.raw,
    ite_eq_left (ServicePlatformBootImage.accepted.mpr v.1), e.run, Option.bind_some,
    ite_eq_left ok, a.ip, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨x,out⟩,m⟩,done,h,rfl⟩
    obtain ⟨n,l,i,r,b⟩ := (concluded v).mp done
    exact ⟨n,l,i,⟨_,r,h⟩,b⟩
  · rintro ⟨n,l,i,⟨⟨x,out⟩,r,h⟩,b⟩
    exact ⟨((x,out),left),(concluded v).mpr ⟨n,l,i,r,b⟩,h,rfl⟩

theorem exact {w fuel u rs left} : raw w fuel = some ((u,rs),left) ↔
    ServicePlatformBootRun.run w ((fuel-28529)/3) = some (u,rs) ∧
      fuel = 28529 + 3*u.reads + left := by
  rw [← ServicePlatformOnlineBudget.exact]
  by_cases v : Valid w
  · exact valid v
  have no : raw w fuel = none := by
    unfold raw
    split
    · rename_i yes
      have bad : ¬ ServiceModeSwitch.admitted w.mode = true :=
        fun r => v ⟨ServicePlatformBootImage.accepted.mp yes,r⟩
      simp only [ServiceModeSwitch.run, ite_eq_right bad, Option.bind_none]
    · rfl
  simp [no, ServicePlatformBootRun.reject v]

#print axioms concluded
#print axioms exact
end FormLang.Architecture.ServicePlatformOnlineRaw
