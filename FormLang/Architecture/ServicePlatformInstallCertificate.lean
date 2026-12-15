import FormLang.Architecture.ServicePlatformInstallBoot
import FormLang.Architecture.ServicePlatformInstallLookup
import FormLang.Architecture.ServicePlatformInstallReadback
import FormLang.Architecture.ServicePlatformInstallCuts

namespace FormLang.Architecture.ServicePlatformInstallCertificate
open BootByteWalk ServicePlatformInstallStep
open ServicePlatformInstallTask (patch)
open ServicePlatformInstallMemory (installed)
open ServicePlatformInstall (setup)

/-- The same post-LIDT state witnesses the exact cut, live descriptors and startup CALL. -/
structure Certificate (m : Bytes) (r : State) : Prop where
  run : ServicePlatformInstallStep.run 385 (setup 0x10007d 0x10cf50 (patch m)) = some r
  pc : r.pc = 0x1000c9
  sp : r.sp = 0x10cf50
  ram : r.ram = installed (patch m)
  idtr : r.idtr = PairedImage.idtr.data.toList
  io : ServiceLoader.block r.ram 0x1000c9 77 = BootPortSetup.bytes.data.toList
  e8 : ServiceLoader.block r.ram 0x100116 5 = [0xe8,0xf2,2,0,0]
  issue : ServicePlatformInstallBoot.issue m 0x1010c0 r = some (ServicePlatformInstallBoot.expected m)
  gate128 : ServicePlatformIntRead.select r.ram 128 = some 0x100229
  gate129 : ServicePlatformIntRead.select r.ram 129 = some 0x100232
  busy : r.ram 0x10109d = 0x8b
  task : readLE r.ram 0x10109a 3 + 2^24 * readLE r.ram 0x10109f 5 = 0x1010c0
  cut : ∀ k, (∃ u, ServicePlatformInstallStep.run k (setup 0x10007d 0x10cf50 (patch m)) = some u ∧
    u.pc = 0x1000c9) ↔ k = 385

theorem table {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    ∃ r, Certificate ram r := by
  obtain ⟨r,path,pc,_,_,sp,mem,id,io,e8⟩ := ServicePlatformInstall.ready h
  obtain ⟨_,g128,g129⟩ := ServicePlatformInstallLookup.live h
  obtain ⟨base,busy,_⟩ := ServicePlatformInstallReadback.task h
  refine ⟨r,path,pc,sp,mem,id,io,e8,ServicePlatformInstallBoot.call h pc sp mem id io e8,
    ?_,?_,?_,?_,ServicePlatformInstallCuts.exact (replay.mp path) pc⟩
  · rw [mem]; exact g128
  · rw [mem]; exact g129
  · rw [mem]; exact busy
  · rw [mem]; exact base

#print axioms table
end FormLang.Architecture.ServicePlatformInstallCertificate
