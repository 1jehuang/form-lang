import FormLang.Architecture.ServicePlatformSelected
import FormLang.Architecture.ServicePlatformFinalLive
import FormLang.Architecture.ServicePlatformFinalSafe

/-! B delivers its pending INT 129 after both guest stores. The saved A
slot is inactive. The live TSS, descriptor and code all come from the
preceding execution, not a refreshed copy of the loader image. -/
namespace FormLang.Architecture.ServicePlatformFinalGate
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open ServicePlatformShim (Called)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost (postAt)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformShimReturn (publish)
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitTail (Done)
open ServicePlatformIntRun (Event)
open BootSerialReturn (S)
open ServicePlatformFirstResume (Output)
open ServicePlatformContinueCall (Entered)
open ServicePlatformExitRun (deliverAt eventAt user)
open ServicePlatformExitBytes (Key)
open ServicePlatformExitDelivery (Normal modelAt)
open ServicePlatformExitSample (Sample)

def handler (s : XSt) (e : Event) := ServicePlatformExitWarm.irqAt true (e.kernel s)

structure Gate (ram : Bytes) (zr : XSt) (a : Event) (u : St) (s : XSt) (m : Bytes)
    (gf : Nat → Nat) (e : Event) : Prop where
  live : ServicePlatformExitLive.Live ram u s m true
  flags : ServicePlatformExitRun.flags s = 0x242
  hit : deliverAt true u s 0x200044 m gf = some e
  normal : Normal u s m gf e true
  gate : BootIDT.invoke staged 129 true (ServicePlatformFirstData.replace s m)
    true (user u s 0x200044) gf = some (modelAt true u s m gf)
  safe : ServicePlatformFinalSafe.Safe zr a e.ram
  kept : ∀ j, Key j → e.ram j = ServicePlatformIntDescriptor.overlay ram ram j
  text : ServicePlatformYieldText.Text e.ram
  serial : ServicePlatformExitSerial.code e.ram = BootSerialReturn.code staged
  setup : ServiceLoader.block e.ram 0x10050b 22 = BootSerialAccess.span staged 0x150b 22
  reset : ServiceLoader.block e.ram 0x100cb0 100 = Scrub.resetBytes
  mem : (handler s e).m.mem = word e.ram
  sample : Sample (handler s e) true

variable {initial ram m : Bytes} {x v z y yr zr : XSt} {B n : Nat} {lsr gf : Nat → Nat}
  {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {a : Event} {row : S}
  {o q out : Output} {w : XSt} {e d : Event}
  {b : Output} {z₂ y₂ : XSt} {m₂ : Bytes}

private theorem linked {u s a} (l : ServicePlatformExitLive.Live ram u s m true)
    (n : Normal u s m gf a true) : ∀ j, Key j → a.ram j = ServicePlatformIntDescriptor.overlay ram ram j := by
  intro j key
  refine (ServicePlatformExitSample.off_at true l n j ?_).trans (l.kept j key)
  change j < 0x116fc8 ∨ 0x117000 ≤ j
  unfold Key at key
  omega

theorem complete_at (h : ServicePlatform.Handoff initial ram)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (g : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformSelected.Selected v a zr)
    (called : Entered p v zr a scratch b z₂)
    (pending : ServicePlatformResultTrace.Pending p v zr a z₂ y₂ m₂) :
    let irq := eventAt true b.user (publish y₂) (postAt .b m₂) gf
    Gate ram zr a b.user (publish y₂) (postAt .b m₂) gf irq := by
  intro irq
  obtain ⟨l,dead⟩ := ServicePlatformFinalLive.live_at h c r g done called pending
  have hit := ServicePlatformExitDelivery.run_at true h l gf
  have norm := ServicePlatformExitDelivery.normalized_at true l gf
  have keep := linked l norm
  have code := ServicePlatformExitLink.code h keep
  have ok := Backend.X64ShippedPaired.staged_paired
  refine ⟨l,ServicePlatformExitFlags.fixed_at pending.outcome.run.path called.entry.df,
    hit,norm,ServicePlatformExitSample.invoke_at true ok l gf,?_,keep,
    ServicePlatformExitSerial.text h keep,ServicePlatformExitSerial.linked h keep,
    code.2.1,code.2.2,(ServicePlatformExitSample.view_at true (irq.kernel (publish y₂))).1,
    ServicePlatformExitSample.sample_at true l norm⟩
  exact ServicePlatformFinalSafe.safe (u := user b.user (publish y₂) 0x200044) pending.final l.top dead

theorem complete (h : ServicePlatform.Handoff initial ram)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (g : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : Done p x v (publish y) a row n yr zr)
    (called : Entered p v zr a scratch b z₂)
    (pending : ServicePlatformResultTrace.Pending p v zr a z₂ y₂ m₂) :
    let irq := eventAt true b.user (publish y₂) (postAt .b m₂) gf
    Gate ram zr a b.user (publish y₂) (postAt .b m₂) gf irq :=
  complete_at h c r g (ServicePlatformSelected.project g done) called pending

#print axioms complete_at
#print axioms complete
end FormLang.Architecture.ServicePlatformFinalGate
