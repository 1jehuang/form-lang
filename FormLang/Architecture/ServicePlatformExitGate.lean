import FormLang.Architecture.ServicePlatformExitFlags
import FormLang.Architecture.ServicePlatformExitReset

/-! From the rejoined A guest through the very same pending INT 129. The
only executable reads of supervisor text here are the stub fetches. Retain
linkage and the explicit cache projection for the handler continuation. -/
namespace FormLang.Architecture.ServicePlatformExitGate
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
open ServicePlatformIntRun (Event)
open ServicePlatformExitBytes (Key)
open ServicePlatformExitDelivery (Normal model)
open ServicePlatformExitSample (Sample)
open ServicePlatformRejoinPaid renaming post → afterFetch

variable {initial ram b m : Bytes} {x w v z y : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : Sys.X86Trap.St} {p : ServiceRun.Pair staged B lsr}
  {o q out : ServicePlatformFirstResume.Output} {e d : ServicePlatformIntRun.Event}
  {ts : List Tenant} {t : Tenant}

def handler (s : XSt) (a : Event) := ServicePlatformExitWarm.irq (a.kernel s)

structure Delivered (ram : Bytes) (x v : XSt) (u : St) (s : XSt) (m : Bytes)
    (gf : Nat → Nat) (a : Event) : Prop where
  live : ServicePlatformExitLive.Live ram u s m
  flags : ServicePlatformExitRun.flags s = 0x242
  hit : deliver u s 0x200044 m gf = some a
  normal : Normal u s m gf a
  gate : BootIDT.invoke staged 129 true (ServicePlatformFirstData.replace s m)
    false (user u s 0x200044) gf = some (model u s m gf)
  safe : ServicePlatformExitSafe.Safe x v a.ram
  slot : word a.ram 0x113000 = 0x113000
  kept : ∀ j, Key j → a.ram j = ServicePlatformIntDescriptor.overlay ram ram j
  text : ServicePlatformYieldText.Text a.ram
  serial : ServicePlatformExitSerial.code a.ram = BootSerialReturn.code staged
  setup : ServiceLoader.block a.ram 0x10050b 22 = BootSerialAccess.span staged 0x150b 22
  reset : ServiceLoader.block a.ram 0x100cb0 100 = Scrub.resetBytes
  mem : (handler s a).m.mem = word a.ram
  sample : Sample (handler s a)
  fits : Quota.Low.Fits (ServicePlatformInitReset.ledger x)

private theorem linked {u s a} (l : ServicePlatformExitLive.Live ram u s m)
    (n : Normal u s m gf a) : ∀ j, Key j → a.ram j = ServicePlatformIntDescriptor.overlay ram ram j := by
  intro j key
  exact (ServicePlatformExitSample.off l n j (by unfold Key at key; omega)).trans (l.kept j key)

/-- This is the fetched instruction from the first rejoin, not a fresh
wrapper or a second read of A's first operand. -/
theorem complete (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a) :
    let a := event out.user (publish y) (afterStores m) gf
    Delivered ram x v out.user (publish y) (afterStores m) gf a ∧
    finish out (.load 7 0) 4 (afterFetch (byte v)) gf 60 = some (publish y,a) := by
  intro a
  have l := ServicePlatformExitLive.live h start c r ret same
  have hit := ServicePlatformExitDelivery.run h l gf
  have n := ServicePlatformExitDelivery.normalized l gf
  have keep := linked l n
  have code := ServicePlatformExitLink.code h keep
  have ok := Backend.X64ShippedPaired.staged_paired
  refine ⟨⟨l,ServicePlatformExitFlags.fixed c r,hit,n,ServicePlatformExitSample.invoke ok l gf,
    ?_,ServicePlatformExitPeer.slot c r,keep,ServicePlatformExitSerial.text h keep,
    ServicePlatformExitSerial.linked h keep,code.2.1,code.2.2,
    (ServicePlatformExitSample.view (a.kernel (publish y))).1,ServicePlatformExitSample.sample l n,
    (start.launch ram gf).fits⟩,?_⟩
  · exact ServicePlatformExitSafe.safe (u := user out.user (publish y) 0x200044) r.trace.final l.top
  · have call : ServicePlatformShimStep.finish out (.load 7 0) 4 (afterFetch (byte v)) =
        some (z,memory v) := c.trace.finish_eq
    simp only [finish,call,Option.bind_eq_bind,Option.bind_some,r.done,hit,pure,a]

#print axioms complete
end FormLang.Architecture.ServicePlatformExitGate
