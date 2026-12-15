import FormLang.Architecture.ServicePlatformPaidRun

namespace FormLang.Architecture.ServicePlatformPaidMiddle
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open ServicePlatformShim (Called)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost (postAt)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformShimReturn (publish)
open ServicePlatformExitGate (Delivered)
open ServicePlatformIntRun (Event)
open ServicePlatformFirstResume (Output)
open ServicePlatformContinueCall (Entered)
open ServicePlatformExitRun (eventAt)
open ServicePlatformExitReset (output)
open ServicePlatformFinalGate (Gate)

variable {initial ram m : Bytes} {x v z y zr w : XSt} {B : Nat} {lsr gf : Nat → Nat}
  {scratch : St} {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}
  {o q out : Output} {a e d : Event}

theorem middle (h : ServicePlatform.Handoff initial ram)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (g : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (selected : ServicePlatformSelected.Selected v a zr) :
    ∃ b z₂ y₂ m₂,
      let irq := eventAt true b.user (publish y₂) (postAt .b m₂) gf
      Entered p v zr a scratch b z₂ ∧ ServicePlatformResultTrace.Pending p v zr a z₂ y₂ m₂ ∧
      Gate ram zr a b.user (publish y₂) (postAt .b m₂) gf irq ∧
      (∀ k, ServicePlatformPaidRun.again (output zr) scratch gf k =
        if k = 62 then some (publish y₂,irq) else none) := by
  obtain ⟨b,resumed⟩ := ServicePlatformContinueEntry.resume_at h c r g selected
  obtain ⟨z₂,entered,ran⟩ := ServicePlatformContinueCall.call resumed
  obtain ⟨y₂,result⟩ := ServicePlatformContinueReturn.finish entered
  obtain ⟨m₂,pending⟩ := ServicePlatformResultTrace.complete entered result
  have gate := ServicePlatformFinalGate.complete_at h c r g selected entered pending
  exact ⟨b,z₂,y₂,m₂,entered,pending,gate,ServicePlatformPaidRun.second entered ran pending gate⟩

#print axioms middle
end FormLang.Architecture.ServicePlatformPaidMiddle
