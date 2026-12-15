import FormLang.Architecture.ServicePlatformInstall
import FormLang.Architecture.ServicePlatformInstallOverlay
import FormLang.Architecture.ServicePlatformInstallPorts
import FormLang.Architecture.ServicePlatformUserSeed

/-! Run the linked long-mode landing, TR and IDT installation, port setup and native CALL. -/
namespace FormLang.Architecture.ServicePlatformInstallBoot
open Backend.X64 Backend.X64ShippedAccept
open BootByteWalk hiding put
open ServicePlatformInstallStep (State run)
open ServicePlatformFirstWrites (put)
open ServicePlatformInstallTask (patch)
open ServicePlatformInstallMemory (installed)

/-- State passed into the native startup interpreter. The trace records setup I/O,
not bytes on the later receipt channel. -/
structure Launch where
  pc : Nat
  cpu : XSt
  ram : Bytes
  tr : Nat
  idtr : List UInt8
  log : BootPortSetup.Trace

/-- The data-operand abstraction still uses the prepared word machine, with
its low mappings warmed. No ELF reload. The CALL uses the executed SP and RA. -/
def words (ram : Bytes) (sp ra : Nat) : XSt :=
  let x := ServiceStart.kernel staged
  let y : XSt := {x with m := {x.m with mem := word ram}}
  ServicePlatformInitWarm.warm (BootCallSite.call (y.set RSP sp) ra)

def ports (r : State) : ServicePlatformInstallPorts.State :=
  ⟨r.pc,UInt8.ofNat r.ax,UInt8.ofNat (r.ax / 256),UInt16.ofNat r.dx,[]⟩

def issue (ram : Bytes) (tr : Nat) (r : State) : Option Launch := do
  let ([],p) ← ServicePlatformInstallPorts.run 36 (ServiceLoader.block r.ram r.pc 77) (ports r) | none
  let (target,ra) ← ServicePlatformLanding.decodeCall ⟨(ServiceLoader.block r.ram p.pc 5).toArray⟩ p.pc
  return ⟨target, words ram r.sp ra, put r.ram (r.sp-8) ra, tr, r.idtr, p.log⟩

/-- Keep the 385-step evaluator folded during downstream symbolic reasoning. -/
@[irreducible] def setup (ram : Bytes) (ip : Nat) : Option Launch := do
  let land ← ServicePlatformLanding.run ⟨(ServiceLoader.block ram ip 15).toArray⟩ ip
  guard (land.ds == 16 && land.es == 16 && land.ss == 16)
  let (pc,tr,m) ← ServicePlatformInstallTask.run land.next (ServiceLoader.block ram land.next 37)
    (ServiceLoader.block ram 0x101098 22) ram
  let r ← run 385 (ServicePlatformInstall.setup pc land.sp m)
  issue ram tr r

def expected (ram : Bytes) : Launch :=
  ⟨0x10040d, ServicePlatformInitInput.input ram, ServicePlatformUserSeed.seed ram, 0x1010c0,
    PairedImage.idtr.data.toList, BootPortSetup.uart ++ BootPortSetup.pit ++ BootPortSetup.pic⟩

variable {initial ram : Bytes}

theorem project (h : ServicePlatform.Handoff initial ram) :
    words ram 0x10cf50 0x10011b = ServicePlatformInitInput.input ram := by
  unfold ServicePlatformInitInput.input ServicePlatformCall.after ServicePlatformCall.before ServiceLoader.state
  rw [ServicePlatform.reload h]
  rfl

theorem call (h : ServicePlatform.Handoff initial ram) {r : State}
    (pc : r.pc = 0x1000c9) (sp : r.sp = 0x10cf50) (mem : r.ram = installed (patch ram))
    (id : r.idtr = PairedImage.idtr.data.toList)
    (io : ServiceLoader.block r.ram 0x1000c9 77 = BootPortSetup.bytes.data.toList)
    (e8 : ServiceLoader.block r.ram 0x100116 5 = [0xe8,0xf2,2,0,0]) :
    issue ram 0x1010c0 r = some (expected ram) := by
  let p : ServicePlatformInstallPorts.State :=
    ⟨0x100116,0xfe,0xe9,0x3fb,BootPortSetup.uart ++ BootPortSetup.pit ++ BootPortSetup.pic⟩
  have ioRun : ServicePlatformInstallPorts.run 36 (ServiceLoader.block r.ram r.pc 77) (ports r) =
      some ([],p) := by
    rw [pc,io,ServicePlatformInstallPorts.exact]
    unfold ports
    rw [pc]
    exact ⟨rfl,rfl⟩
  have jump : ServicePlatformLanding.decodeCall ⟨(ServiceLoader.block r.ram p.pc 5).toArray⟩ p.pc =
      some (0x10040d,0x10011b) := by
    change ServicePlatformLanding.decodeCall ⟨(ServiceLoader.block r.ram 0x100116 5).toArray⟩ 0x100116 = _
    rw [e8]
    decide +kernel
  unfold issue
  rw [ioRun]
  simp only [Option.bind_eq_bind, Option.bind_some, jump, pure, sp, project h, id]
  change some (Launch.mk 0x10040d _ (put r.ram 0x10cf48 0x10011b) _ _ _) = _
  rw [mem,ServicePlatformInstallOverlay.exact]
  rfl

theorem ready (h : ServicePlatform.Handoff initial ram) :
    setup ram 0x100049 = some (expected ram) := by
  have head : ServicePlatformLanding.run ⟨(ServiceLoader.block ram 0x100049 15).toArray⟩ 0x100049 =
      some ⟨16,16,16,0x10cf50,0x100058⟩ := by
    rw [(ServicePlatformInstallLink.sites h).2.2.2.2.2]
    decide +kernel
  obtain ⟨r,path,pc,_,_,sp,m,id,io,e8⟩ := ServicePlatformInstall.ready h
  unfold setup
  rw [head]
  simp only [Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, Bool.and_true, guard, ite_true,
    pure, ServicePlatformInstallTask.run_at h, path]
  exact call h pc sp m id io e8

#print axioms project
#print axioms call
#print axioms ready
end FormLang.Architecture.ServicePlatformInstallBoot
