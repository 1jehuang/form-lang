import FormLang.Architecture.ServicePlatformFirstFrame
import FormLang.Architecture.ServicePlatformFirstSetup

/-! Join the walked launch to the first user switch and the original pair.
The projected gate takes its stack top and user fields from this execution.
BootIDT.invoke still uses the staged supervisor and the launch's aligned word
map. It replaces user memory in BootGate.prior, not a full interrupt on the
updated byte map. The shim observation is physical, not a user page walk. -/
namespace FormLang.Architecture.ServicePlatformFirstEntry
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformFirstResume ServicePlatformFirstData ServicePlatformFirstSetup
open ServicePlatformFirstEffect ServicePlatformFirstFrame ServicePlatformFirstGDT
open ServicePlatformFirstSwitch ServicePlatformFirstWalk ServicePlatformRun
open ServiceStart (Initial afterInt)

variable {initial ram m : Bytes} {x y z : XSt} {u : St} {scratch : St}

private theorem restored {n : Bytes}
    (fetch : pull .a 0x10035c 39 m PairedImage.restoreBytes = some (PairedImage.restoreBytes,n))
    (exec : BootRestore.executeCode PairedImage.restoreBytes
      (BootRestore.view (replace y n) false scratch) = some u) (ok : Allowed n u) :
    restore y m scratch = some ⟨replace y n,n,observed n u⟩ := by
  have check : ServicePlatformFirstResume.check n u = true := by
    simp only [ServicePlatformFirstResume.check,ok.gdtr,ok.check,beq_self_eq_true,Bool.and_self]
  simp only [restore,fetch,Option.bind_eq_bind,Option.bind_some,
    ServicePlatformSwitchReturn.restore_eq,exec,check,guard,↓reduceIte,pure]
  rfl

private theorem result {t : Tenant} {a b : Bytes} {o : Output}
    (job : beginJob t x m = some (z,a)) (armed : arm z a = some (y,b))
    (ret : restore y b scratch = some o) : run t x m scratch = some o := by
  simp only [run,job,Option.bind_eq_bind,Option.bind_some,armed,ret]

private theorem switch_view (h : Switched x y) (n : Bytes) : Switched x (replace y n) := by
  rcases h with ⟨job,load,root,tlb,psc,sp,flags,regs⟩
  constructor <;> simp only [replace,XSt.r] <;> assumption

private theorem initial_view (h : Initial false u) (n : Bytes) : Initial false (observed n u) :=
  ⟨h.regs,h.pc,h.cs,h.flags,h.sp,h.ss,h.user⟩

private theorem allowed_view {n : Bytes} (h : Allowed n u) : Allowed n (observed n u) :=
  ⟨h.gdtr,h.data,h.code,h.check,h.outcome⟩

/-- Observations of the same run, including the 15 POPs, skipped pair,
five IRET fields and actual memory used by the TSS stack read. -/
structure Returned (t : Tenant) (x : XSt) (m : Bytes) (scratch : St) (o : Output) : Prop where
  execute : run t x m scratch = some o
  switched : Switched x o.cpu
  bytes : o.ram = finalRam t m
  words : o.cpu.m.mem = word o.ram
  current : word o.ram 0x101128 = 0x109000
  tss : word o.ram 0x1010c4 = 0x10d000
  top : 8 * o.user.rsp0 = 0x10d000
  allowed : Allowed o.ram o.user
  first : Initial false o.user
  shim : Guest.Shim.fetch (ServiceLoader.block o.ram 0x200000 80) o.user.rip = some (.int 128,2)

variable {B k : Nat} {lsr : Nat → Nat} {s : ServiceModeSwitch.Input} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

/-- Both restores and the guest entries downstream use the first dispatch's
actual output. No new choice of pair or independent first gate is made. -/
def Joined (p : ServiceRun.Pair staged B lsr) (code : ByteArray) (x : XSt) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (o : Output) :=
  ∃ irq handled dispatched v x' y' z' w r,
    BootIDT.invoke code 128 true (ServiceExitGate.supervisor (BootExitContext.kernel staged false) x)
      false (afterInt o.user) gf = some irq ∧
    ServiceLoaderTrace.Yield staged false x o.user gf retire irq handled dispatched code ∧
    ServiceLoaderTrace.Continuation p scratch gf retire code dispatched v x' y' z' w r

private theorem assemble {t : Tenant} {v : St} {a zmem : Bytes} {b : ByteArray}
    (h : ServicePlatform.Handoff initial ram) (image : PairedImage.accept b = true)
    (previous : (ServiceLoader.state staged ram).m.mem = word ram)
    (retained : BootRestore.Retained false (ServiceLoader.state staged ram) x)
    (job : beginJob t x m = some (selected x,published t m))
    (armJob : arm (selected x) (published t m) = some (y,a))
    (code : pull .a 0x10035c 39 a PairedImage.restoreBytes = some (PairedImage.restoreBytes,zmem))
    (final : zmem = finalRam t m) (sw : Switched x y) (kept : Kept zmem ram)
    (boot : BootRestore.execute b (BootRestore.view x false scratch) = some u)
    (init : Initial false u)
    (shim : Guest.Shim.fetch (ServiceLoader.block (ServiceLoader.load staged ram) 0x200000 80)
      u.rip = some (.int 128,2))
    {irq handled dispatched : XSt} (yielded : ServiceLoaderTrace.Yield staged false x u gf retire
      irq handled dispatched b) {x' y' z' : XSt} {w r : St}
    (tail : ServiceLoaderTrace.Continuation p scratch gf retire b dispatched v x' y' z' w r) :
    ∃ o, Returned t x m scratch o ∧ Joined p b x scratch gf retire o := by
  obtain ⟨user,exec,first,same⟩ := ServicePlatformFirstFrame.transfer (y := y) image
    (congrFun previous) retained kept boot init
  have ok : Allowed zmem user := allowed h (fun i lo hi => kept.word i (.inl ⟨lo,hi⟩)) first
  have words : word zmem 0x101128 = 0x109000 ∧ word zmem 0x1010c4 = 0x10d000 := by
    rw [final]; exact readback t m
  have top : 8 * (observed zmem user).rsp0 = 0x10d000 := by
    change 8 * (word zmem 0x1010c4 / 8) = _
    rw [words.2]
  have seen : Guest.Shim.fetch (ServiceLoader.block zmem 0x200000 80) user.rip =
      some (.int 128,2) := by
    rw [ServicePlatform.reload h, init.pc] at shim
    rw [kept.shim, first.pc]; exact shim
  have event := ServicePlatformFirstFrame.invoke same words.2 yielded.invoke
  have gate : ServiceLoaderTrace.Yield staged false x (observed zmem user) gf retire
      irq handled dispatched b := by
    refine ⟨?_,yielded.entry,yielded.live,yielded.handled,yielded.bypass,yielded.path,
      yielded.selected,yielded.branch,yielded.plan,yielded.published,yielded.peer,
      yielded.own,yielded.ready,yielded.quota⟩
    rw [same]; exact yielded.invoke
  refine ⟨⟨replace y zmem,zmem,observed zmem user⟩,?_,?_⟩
  · exact ⟨result job armJob (restored code exec ok),switch_view sw zmem,final,rfl,
      words.1,words.2,top,allowed_view ok,initial_view first zmem,seen⟩
  · exact ⟨irq,handled,dispatched,v,x',y',z',w,r,event,gate,tail⟩

theorem enter (h : ServicePlatform.Handoff initial ram)
    (started : Started ram s scratch gf retire p x k) (live : Live ram m)
    (pad : Bytes) (t : Tenant) :
    ∃ o, Returned t x m scratch o ∧
      Joined p (ServicePlatformSnapshot.image ram pad) x scratch gf retire o := by
  obtain ⟨job,armed,code,sw,post⟩ := ServicePlatformFirstSetup.fetch h live t x
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,boot,init,shim,yielded,tail⟩ := started.entries pad
  exact assemble h (ServicePlatformSnapshot.admitted h pad).1 started.memory
    ((started.launch pad gf).retained false) job armed code rfl sw post.kept boot init shim yielded tail

#print axioms enter

end FormLang.Architecture.ServicePlatformFirstEntry
