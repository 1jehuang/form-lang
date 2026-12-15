import FormLang.Architecture.ServicePlatformShimRetFrame
import FormLang.Architecture.ServicePlatformShimPair
import FormLang.Architecture.ServicePlatformShimSafe
import FormLang.Architecture.ServicePlatformShimDma
import FormLang.Architecture.ServicePlatformConsole

/-! At the translated CALL, take the warm word projection of the same live
state. The 60 steps stop before RET. The return and two publication stores
are separate word effects, not a claim of physical instruction delivery. -/
namespace FormLang.Architecture.ServicePlatformShimOutcome
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformShim (Called memory)
open ServicePlatformShimReturn (Published publish)
open ServicePlatformInitBytes (byte)
open ServicePlatformRun (Started)

variable {initial ram : Bytes} {x v z : XSt} {B k : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : Sys.X86Trap.St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {o e w q d out}

/-- Compare both trap frames to the post-dispatch state and the aligned
quota words to the original startup state, not to a reset or fresh entry. -/
structure Outcome (x v z y : XSt) : Prop where
  run : Published z y 60
  ret : Guest.RetAccess.Return .a y
  root : y.m.cr3 = z.m.cr3
  saved : ∀ i j, j < 22 → (publish y).m.mem (BootInterrupt.frame i + 8*j) =
    word (byte v) (BootInterrupt.frame i + 8*j)
  quota : ∀ a, ServiceLoaderTrace.QuotaKey a → a%8 = 0 → (publish y).m.mem a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (fun j => (publish y).m.mem (8*j)) i 1 false

theorem finish (c : Called ram x scratch gf retire p o e w q d v out z) :
    ∃ y, Outcome x v z y := by
  obtain ⟨y,n,pub⟩ := ServicePlatformShimReturn.execute c.entry c.write c.ptr c.ret
  have eq := ServicePlatformShimPrice.price c.entry pub.path
  subst n
  obtain ⟨ret,root⟩ := ServicePlatformShimRet.returned c.entry c.ret pub
  obtain ⟨saved,quota⟩ := ServicePlatformShimRetFrame.frame pub c.write c.ptr
  refine ⟨y,pub,ret,root,?_,?_,ServicePlatformShimRetFrame.held pub c.write c.ptr c.words c.held⟩
  · intro i j hj
    exact (saved i j hj).trans ((congrFun c.words _).trans (c.saved i j hj))
  · intro a key aligned
    exact (quota a key).trans ((congrFun c.words a).trans (c.quota a key aligned))

/-- The guarantees are forced for every execution reaching the wrapper RET. -/
theorem every_return (c : Called ram x scratch gf retire p o e w q d v out z) {y n}
    (run : XSteps Invoke.program 0 z Guest.Low.Wrapper.exitPC y n) : n = 60 ∧ Outcome x v z y := by
  obtain ⟨a,r⟩ := finish c
  obtain ⟨rfl,rfl⟩ := ret_det Guest.Low.Wrapper.terminal run r.run.path
  exact ⟨rfl,r⟩

/-- The live projection and the original, voluntarily scheduled pair agree
on both output words, the response and the pre-RET instruction count. -/
theorem matched (p : ServiceRun.Pair staged B lsr) {y}
    (r : Outcome x v z y) :
    let viewed := publish y
    let original := publish p.a.guest.z
    viewed.m.mem (Placement.dataPA .a) = original.m.mem (Placement.dataPA .a) ∧
    viewed.m.mem (Placement.dataPA .a + 8) = original.m.mem (Placement.dataPA .a + 8) ∧
    Guest.Call.result .a viewed = Guest.Call.result .a original ∧ p.a.guest.n = 60 := by
  obtain ⟨n,_,ref⟩ := ServicePlatformShimPair.pair p
  exact ⟨r.run.ok.trans ref.ok.symm,r.run.value.trans ref.value.symm,
    r.run.result.trans ref.result.symm,n⟩

/-- Count each yield dispatch once, and each guest shim and wrapper once.
The other 44 steps are the startup caller, counted inside k + 49. -/
theorem bound (run : Started ram mode scratch gf retire p x k) :
    p.counted + 44 + (k+49) ≤ 23679 + 2*BootSerialReturn.rowBound B := by
  have paid := (ServicePlatformShimPair.cost p).2
  have launch := (run.launch ram gf).bound
  omega

open Hardware
open ServicePlatformDma (Schedule Batch roots requests merge)
open Sys.KBootPages (Tenant)

/-- Reuse this pair for every checked schedule of the right length. The
exterior memory comparison is at CALL, before the warm word projection. -/
def All (ram : Bytes) (x : XSt) (scratch : Sys.X86Trap.St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr) (k : Nat) : Prop :=
  ∀ (s : Schedule) (last : Batch) (t : Tenant), s.length = k+49 →
    let dev := ServiceDma.run (requests last s) ram
    ∃ o e w q d v out z v' z' y,
      ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
      Called ram x scratch gf retire p o e w q d v out z ∧
      ServicePlatformShimDma.execute ram scratch gf s last t = some (z,memory v,dev.2) ∧
      ServicePlatformShim.execute ram scratch gf (roots s) t = some (z',memory v') ∧
      memory v = merge (memory v') dev.1 ∧ Outcome x v z y ∧
      Guest.Call.result .a (publish y) = Guest.Call.result .a (publish p.a.guest.z)

theorem all (h : ServicePlatform.Handoff initial ram)
    (run : Started ram mode scratch gf retire p x k) : All ram x scratch gf retire p k := by
  intro s last t len
  obtain ⟨o,e,w,q,d,v,out,z,v',z',entry,c,used,idle,same⟩ :=
    ServicePlatformShimDma.first h run s last t len
  obtain ⟨y,r⟩ := finish c
  exact ⟨o,e,w,q,d,v,out,z,v',z',y,entry,c,used,idle,same,r,(matched p r).2.2.1⟩

/-- Existence does not require a caller-supplied pair or a live user state.
Console observations are of this same pair under the bounded-ready model. -/
theorem execute (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (scratch : Sys.X86Trap.St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (uart : BootSerialReturn.Within B lsr) :
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k j : Nat),
      Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p j ∧
      p.counted + 44 + (k+49) ≤ 23679 + 2*BootSerialReturn.rowBound B ∧
      All ram x scratch gf retire p k := by
  obtain ⟨p,x,k,j,run,io⟩ := ServicePlatformConsole.execute h ready scratch gf retire uart
  exact ⟨p,x,k,j,run,io,bound run,all h run⟩

#print axioms matched
#print axioms bound
#print axioms all
#print axioms execute
#print axioms finish
#print axioms every_return
end FormLang.Architecture.ServicePlatformShimOutcome
