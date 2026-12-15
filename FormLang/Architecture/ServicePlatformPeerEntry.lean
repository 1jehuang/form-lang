import FormLang.Architecture.ServicePlatformPeerSetup
import FormLang.Architecture.ServicePlatformPeerFrame

/-! Restore B on the byte image of the dispatcher that selected it. Only
consumed frame words are transferred from the original continuation. The
next gate is a comparison with that continuation's supervisor projection,
not a second interrupt executed on the updated physical RAM. -/
namespace FormLang.Architecture.ServicePlatformPeerEntry
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open ServicePlatformFirstResume (Output pull)
open ServicePlatformFirstFrame (observed)
open ServicePlatformFirstData (replace)
open ServicePlatformFirstGDT (Allowed)
open ServicePlatformPeerEffect ServicePlatformPeerSwitch ServicePlatformPeerSetup
open ServicePlatformPeerResume (restoreAt runAt run)
open ServiceHandoff (jobId)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformYieldAgreement (Compared)
open ServicePlatformSnapshot (image)
open BootCallSite (reload service)
open ServiceStart (Initial afterInt)

variable {initial ram m n : Bytes} {x y w : XSt} {u scratch : St} {o : Output} {e : Event}

theorem restored_at (i : Bool)
    (read : pull (jobId i) 0x10035c 39 m PairedImage.restoreBytes = some (PairedImage.restoreBytes,n))
    (exec : BootRestore.executeCode PairedImage.restoreBytes
      (BootRestore.view (replace y n) i scratch) = some u) (ok : Allowed n u) :
    restoreAt i y m scratch = some ⟨replace y n,n,observed n u⟩ := by
  have check : ServicePlatformFirstResume.check n u = true := by
    simp only [ServicePlatformFirstResume.check,ok.gdtr,ok.check,beq_self_eq_true,Bool.and_self]
  cases i <;> simp only [restoreAt,ServicePlatformYieldRead.exact_block,read,Option.bind_eq_bind,
    Option.bind_some,ServicePlatformSwitchReturn.restore_eq,exec,check,guard,↓reduceIte,pure,observed]

theorem result_at (i : Bool) {q : Output} (a : Setup ram w i)
    (ret : restoreAt i (preparedAt i w) (armedAt i (publishedAt i (byte w))) scratch = some q) :
    runAt i w scratch = some q := by
  simp only [runAt,a.start,Option.bind_eq_bind,Option.bind_some,a.stack,ret]

private theorem shim (h : ServicePlatform.Handoff initial ram) (pad : Bytes)
    (l : ServicePlatformPeerData.Kept m ram) :
    ServiceLoader.block m 0x200000 80 = Guest.Shim.region (image ram pad) := by
  have guest := (ServiceLoader.code staged_receipt ram).2
  rw [ServicePlatform.reload h] at guest
  rw [l.shim,guest,Guest.Shim.region,Guest.Shim.region,
    ServicePlatformSnapshot.window h pad 0x19000 0x19050 (by decide) (by decide)]

private theorem initial_view (h : Initial true u) (n : Bytes) : Initial true (observed n u) :=
  ⟨h.regs,h.pc,h.cs,h.flags,h.sp,h.ss,h.user⟩

theorem allowed_view (h : Allowed n u) : Allowed n (observed n u) :=
  ⟨h.gdtr,h.data,h.code,h.check,h.outcome⟩

private theorem top_view (h : word n 0x1010c4 = 0x117000) (u : St) :
    8 * (observed n u).rsp0 = 0x117000 := by
  change 8 * (word n 0x1010c4 / 8) = _
  rw [h]

structure Returned (w : XSt) (scratch : St) (q : Output) : Prop where
  execute : run w scratch = some q
  switched : Switched w q.cpu
  bytes : q.ram = finalRam (byte w)
  words : q.cpu.m.mem = word q.ram
  current : word q.ram 0x101128 = 0x113000
  tss : word q.ram 0x1010c4 = 0x117000
  top : 8 * q.user.rsp0 = 0x117000
  allowed : Allowed q.ram q.user
  first : Initial true q.user
  shim : Guest.Shim.fetch (ServiceLoader.block q.ram 0x200000 80) q.user.rip = some (.int 128,2)
  tables : ServicePlatformUserTables.Tables q.ram

variable {B k : Nat} {lsr gf : Nat → Nat} {mode : ServiceModeSwitch.Input}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

/-- Both gate observations, the warm dispatch and B's restore use one set of
witnesses. The TSS read in the second invocation comes from the live store. -/
abbrev Linked (p : ServiceRun.Pair staged B lsr) (code : ByteArray) (x : XSt) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (o : Output) (e : Event) (w : XSt) (q : Output)
    (irq handled dispatched : XSt) (v : St) (x' y' z' : XSt) (w' r : St) :=
    BootIDT.invoke code 128 true (ServiceExitGate.supervisor (BootExitContext.kernel staged false) x)
      false (afterInt o.user) gf = some irq ∧
    ServicePlatformIntObserve.Match (e.kernel o.cpu) irq ∧
    ServiceLoaderTrace.Yield staged false x o.user gf retire irq handled dispatched code ∧
    ServiceLoaderTrace.Continuation p scratch gf retire code dispatched v x' y' z' w' r ∧
    Compared w dispatched ∧
    q.user = observed q.ram {v with mem := (BootRestore.view q.cpu true scratch).mem} ∧
    BootIDT.invoke code 128 true
      (ServiceExitGate.supervisor (BootExitContext.kernel staged true) (reload service dispatched))
      true (afterInt q.user) gf = some x'

def Joined (p : ServiceRun.Pair staged B lsr) (code : ByteArray) (x : XSt) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (o : Output) (e : Event) (w : XSt) (q : Output) :=
  ∃ irq handled dispatched v x' y' z' w' r,
    Linked p code x scratch gf retire o e w q irq handled dispatched v x' y' z' w' r

theorem enter (h : ServicePlatform.Handoff initial ram)
    (start : ServicePlatformRun.Started ram mode scratch gf retire p x k) (a : Setup ram w)
    (s : ServicePlatformYield.Selected ram x scratch gf retire p o e w) (pad : Bytes) :
    ∃ q, Returned w scratch q ∧ Joined p (image ram pad) x scratch gf retire o e w q := by
  obtain ⟨irq,y,z,v,x',y',z',w',r,inv,m,path,tail,cmp⟩ := s.agree pad
  have saved : BootRestore.Retained true (reload service z)
      (replace (prepared w) (finalRam (byte w))) := by
    intro j hj
    exact (a.live.kept.frame (prepared w) j hj).trans ((path.peer j hj).trans
      (((start.launch pad gf).retained true j hj).trans (congrFun start.memory _))).symm
  obtain ⟨u,exec,init,same⟩ := ServicePlatformPeerFrame.transfer
    (ServicePlatformSnapshot.admitted h pad).1 saved tail.1 tail.2.1
  have gd := ServicePlatformPeerFrame.allowed h a.live.kept.gdt init
  obtain ⟨current,tss⟩ := readback (byte w)
  have event := ServicePlatformPeerFrame.invoke same tss tail.2.2.2.1.invoke
  let n := finalRam (byte w)
  have seen : Guest.Shim.fetch (ServiceLoader.block n 0x200000 80) u.rip = some (.int 128,2) := by
    rw [shim (m := n) h pad a.live.kept, init.pc, ← tail.2.1.pc]
    exact tail.2.2.1
  refine ⟨⟨replace (prepared w) n,n,observed n u⟩,?_,?_⟩
  · exact ⟨result_at true a (restored_at true a.code exec gd),a.switched.replace n,rfl,rfl,current,tss,
      top_view tss u,allowed_view gd,initial_view init n,seen,a.live.tables⟩
  · exact ⟨irq,y,z,v,x',y',z',w',r,inv,m,path,tail,cmp,congrArg (observed n) same,event⟩

#print axioms restored_at
#print axioms result_at
#print axioms allowed_view
#print axioms enter
end FormLang.Architecture.ServicePlatformPeerEntry
