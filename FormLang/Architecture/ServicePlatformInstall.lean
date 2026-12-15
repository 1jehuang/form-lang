import FormLang.Architecture.ServicePlatformInstallLoop
import FormLang.Architecture.ServicePlatformInstallTail
import FormLang.Architecture.ServicePlatformInstallLink
import FormLang.Architecture.ServicePlatformInstallTask

/-! Execute all 35 gate writes, their nested CALLs and RETs, and LIDT, fetching from live RAM. -/
namespace FormLang.Architecture.ServicePlatformInstall
open BootByteWalk ServicePlatformInstallStep ServicePlatformInstallMemory
open ServicePlatformInstallTask (patch)

private theorem load {s : State} (txt : Text s.ram) (pc : s.pc = 0x1000c1) :
    ∃ z, Path s z 1 ∧ z.pc = 0x1000c9 ∧ z.ax = s.ax ∧ z.dx = s.dx ∧ z.sp = s.sp ∧
      z.ram = s.ram ∧ z.idtr = ServiceLoader.block z.ram 0x1010ae 10 :=
  ⟨_,ServicePlatformInstallHeader.lidt txt pc,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem table {s : State} (txt : Text s.ram) (pc : s.pc = 0x10007d) (sp : s.sp = 0x10cf50) :
    ∃ r, Path s r 385 ∧ r.pc = 0x1000c9 ∧ r.ax = 16 ∧ r.dx = 0xee00 ∧ r.sp = 0x10cf50 ∧
      r.ram = installed s.ram ∧ r.idtr = ServiceLoader.block r.ram 0x1010ae 10 := by
  have a := ServicePlatformInstallHeader.header txt pc
  let b := {s with pc := 0x10008c, di := 0x102000, si := 0x100d14, cx := 32}
  obtain ⟨r,p,k,_,_,di,rsp,mem,dx⟩ :=
    ServicePlatformInstallLoop.rows (s:=b) txt rfl rfl rfl rfl sp 32 (by decide)
  have t := ServicePlatformInstallTail.tail (s:=r) (m:=s.ram) txt k di (dx (by decide)) rsp mem
  have written : Text (installed s.ram) := txt.keep fun a _ hi => low _ a (by omega)
  let z := {r with pc := 0x1000c1, ax := 16, dx := 0xee00, di := 0x102820, ram := installed s.ram}
  obtain ⟨u,l,atPC,ax,edx,stack,ram,id⟩ := load (s:=z) written rfl
  exact ⟨u,((a.trans p).trans t).trans l,atPC,ax,edx,stack.trans rsp,ram,id⟩

/-- LTR has just consumed AX. The other inputs are overwritten before use. -/
def setup (pc sp : Nat) (m : Bytes) : State := ⟨pc,0x28,0,0,0,0,sp,[],m⟩

private theorem kept (m : Bytes) (a n : Nat) (below : a+n ≤ 0x10109a ∨ 0x1010a0 ≤ a)
    (hi : a+n ≤ 0x102000) :
    ServiceLoader.block (installed (patch m)) a n = ServiceLoader.block m a n := by
  apply congrArg List.ofFn
  funext i
  exact (low (patch m) (a+i.val) (by omega)).trans (ServicePlatformInstallTask.off m _ (by omega))

theorem ready {initial ram} (h : ServicePlatform.Handoff initial ram) :
    ∃ r, run 385 (setup 0x10007d 0x10cf50 (patch ram)) = some r ∧
      r.pc = 0x1000c9 ∧ r.ax = 16 ∧ r.dx = 0xee00 ∧ r.sp = 0x10cf50 ∧
      r.ram = installed (patch ram) ∧ r.idtr = PairedImage.idtr.data.toList ∧
      ServiceLoader.block r.ram 0x1000c9 77 = BootPortSetup.bytes.data.toList ∧
      ServiceLoader.block r.ram 0x100116 5 = [0xe8,0xf2,2,0,0] := by
  obtain ⟨a,b,reg,io,call,_⟩ := ServicePlatformInstallLink.sites h
  have txt : Text ram := ⟨a,b⟩
  have after : Text (patch ram) := txt.keep fun j _ hi => ServicePlatformInstallTask.off ram j (by omega)
  obtain ⟨r,p,pc,ax,dx,sp,mem,id⟩ := table (s:=setup 0x10007d 0x10cf50 (patch ram)) after rfl rfl
  change r.ram = installed (patch ram) at mem
  refine ⟨r,replay.mpr p,pc,ax,dx,sp,mem,id.trans ?_,?_,?_⟩
  · rw [mem, kept _ _ _ (by decide) (by decide), reg]
  · rw [mem, kept _ _ _ (by decide) (by decide), io]
  · rw [mem, kept _ _ _ (by decide) (by decide), call]

#print axioms table
#print axioms ready
end FormLang.Architecture.ServicePlatformInstall
