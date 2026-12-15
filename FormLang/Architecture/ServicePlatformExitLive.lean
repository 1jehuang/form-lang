import FormLang.Architecture.ServicePlatformExitRun
import FormLang.Architecture.ServicePlatformExitRecord
import FormLang.Architecture.ServicePlatformExitMark

/-! Derive gate, stub, record and machine facts on post-store RAM, including
for DMA schedules. In particular the live user stack comes from the actual
RET and neither the vector nor the job record is taken from a new boot. -/
namespace FormLang.Architecture.ServicePlatformExitLive
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformInitBytes (byte)
open ServicePlatformRun (Started)
open ServicePlatformShim (Called memory)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformExitRun
open ServicePlatformIntDescriptor (overlay)
open ServicePlatformExitBytes (Key)

structure Live (ram : Bytes) (u : St) (s : XSt) (m : Bytes) (i : Bool := false) : Prop where
  cs : u.cs = 0x23
  ss : u.ss = 0x1b
  top : 8*u.rsp0 = BootPair.token i + 16384
  stack : s.r RSP = 0x205000
  root : s.m.cr3 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096
  cpl : s.m.cpl = 3
  current : word m 0x101128 = BootPair.token i
  tss : word m 0x1010c4 = BootPair.token i + 16384
  record : word m (BootPair.token i + 8) = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096
  peer : word m (BootPair.token i + 16) = BootPair.token (!i)
  metadata : (word m (BootPair.token i + 24), BitVec.ofNat 64 (word m (BootPair.token i + 32))) =
    Receipt.job staged (BootTraceSample.offset i)
  ok : word m (BootTraceSample.physical i) = 1
  value : word m (BootTraceSample.physical i + 8) = ServicePlatformShimReturn.answer (ServiceHandoff.jobId i)
  tables : ServicePlatformUserTables.Tables m
  marked : ServiceSupervisor.postRam m (ServiceHandoff.jobId i) = m
  kept : ∀ a, Key a → m a = overlay ram ram a
  idtr : ServicePlatformIntRead.idtr m = PairedImage.idtr
  descriptor : ServicePlatformIntDescriptor.read m 0x102810 = ⟨0x232,8,0xee00,16,0⟩
  target : ServicePlatformIntRead.select m 129 = some 0x100232

variable {initial ram b m : Bytes} {x w v z y : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : Sys.X86Trap.St} {p : ServiceRun.Pair staged B lsr}
  {o q out : ServicePlatformFirstResume.Output} {e d : ServicePlatformIntRun.Event}
  {ts : List Tenant} {t : Tenant}

theorem Live.code {u s i} (l : Live ram u s m i) (a : Nat) (lo : 0x100232 ≤ a) (hi : a < 0x10023a) :
    m a = ram a :=
  (l.kept a (.inl (by omega))).trans (ServicePlatformIntDescriptor.off _ _ _ (by omega))

private theorem stack (r : Pending p x v z y m) : (publish y).r RSP = 0x205000 := by
  have store (s : XSt) (src d : Nat) := (ServicePlatformInvokeRegs.control s src d).2.2.2 RSP
  exact (store _ 2 8).trans ((store _ 0 0).trans r.trace.outcome.ret.popped)

theorem live (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a) :
    Live ram out.user (publish y) (afterStores m) := by
  have kept := ServicePlatformExitBytes.kept h start c r ret same
  have reg (a : Nat) (lo : 0x1010ae ≤ a) (hi : a < 0x1010b8) : afterStores m a = ram a :=
    (kept a (.inr (.inl ⟨by omega,hi,by omega⟩))).trans (ServicePlatformIntDescriptor.off _ _ _ (by omega))
  obtain ⟨idtr,desc,pc⟩ := ServicePlatformIntRead.exit_lookup h reg
    (fun a lo hi => kept a (.inr (.inr ⟨lo,hi⟩)))
  obtain ⟨root,other,md⟩ := ServicePlatformExitRecord.record h start c r ret same
  obtain ⟨cur,tss⟩ := ServicePlatformExitBytes.control c r
  obtain ⟨ok,value⟩ := ServicePlatformInvokePost.words m
  have f := c.resumed.returned
  have l := r.trace.ordered.ready
  exact ⟨f.fields.cs,f.fields.ss,f.top,stack r,l.root,l.cpl,cur,tss,root,other,md,ok,value,
    l.tables,ServicePlatformExitMark.marked r,kept,idtr,desc,pc⟩

#print axioms Live.code
#print axioms live
end FormLang.Architecture.ServicePlatformExitLive
