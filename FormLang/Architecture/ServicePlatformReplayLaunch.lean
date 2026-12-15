import FormLang.Architecture.ServicePlatformBootRun
import FormLang.Architecture.ServicePlatformReplayWindows

namespace FormLang.Architecture.ServicePlatformReplayLaunch
open Backend.X64 BootByteWalk Hardware
open ServicePlatformDma (Schedule Batch)
open ServicePlatformReplayWindows (shareDispatch dispatch_eq memory memory_eq)

def drive : Nat → Nat → XSt → Option (Nat × XSt)
  | 0, pc, x => some (pc,x)
  | n+1, pc, x => do
    let (q,y) ← ServicePlatformStep.step pc x
    drive n q y

private theorem follow {ram pc x q y n} (path : ServicePlatformStep.Path ram pc x q y n) :
    drive n pc x = some (q,y) := by
  induction path with
  | refl => rfl
  | cons _ op _ ih => rw [drive,op]; exact ih

/-- Execute the launch on the CPU projection and compute DMA replies separately. -/
def returned (ram : Bytes) (s : Schedule) (last : Batch) (ip : Nat) :
    Option (XSt × Bytes × List ServiceDma.Reply) := do
  guard (s.length == 782)
  let a ← ServicePlatformInstallBoot.setup ram ip
  let (pc,y) ← drive s.length a.pc a.cpu
  guard (pc == 0x10011b)
  return (y,(memory ram s last (shareDispatch y true).val).val,
    (ServiceDma.run (ServicePlatformDma.requests last s) ram).2)

private theorem project {ram x} (s : Schedule) (last : Batch)
    (f : Nat → Nat → XSt → Option (Nat × XSt))
    (a : ServicePlatformInstallBoot.Launch)
    (setup : ServicePlatformInstallBoot.setup ram 0x100049 = some a)
    (run : f 782 a.pc a.cpu = some (0x10011b,x)) :
    (do
      guard (s.length == 782)
      let b ← ServicePlatformInstallBoot.setup ram 0x100049
      let (pc,y) ← f s.length b.pc b.cpu
      guard (pc == 0x10011b)
      return (y,(memory ram s last (shareDispatch y true).val).val,
        (ServiceDma.run (ServicePlatformDma.requests last s) ram).2)) =
    if s.length = 782 then
      some (x,ServicePlatformDma.memory ram s last x,
        (ServiceDma.run (ServicePlatformDma.requests last s) ram).2) else none := by
  by_cases len : s.length = 782
  · simp [len,setup,run,guard,dispatch_eq,memory_eq]
  · simp [len,guard]

theorem exact {initial ram} (h : ServicePlatform.Handoff initial ram) (s : Schedule) (last : Batch) :
    returned ram s last 0x100049 = ServicePlatformDma.returned ram s last := by
  obtain ⟨_,x,k,_,started,_⟩ := ServicePlatformConsole.execute h ServiceModeSwitch.witness
    Sys.X86Trap.u0 id ServiceResume.silent BootSerialReturn.within_ready
  have launch := started.launch ram id
  obtain rfl := ServicePlatformInstallPrice.price launch
  have run := follow (ServicePlatformStepLaunch.run h launch)
  have eq := ServicePlatformDma.exact_return h started s last
  have count : 733 + 49 = 782 := rfl
  rw [count] at run eq
  exact (project s last drive _ (ServicePlatformInstallBoot.ready h) run).trans eq.symm

#print axioms exact
end FormLang.Architecture.ServicePlatformReplayLaunch
