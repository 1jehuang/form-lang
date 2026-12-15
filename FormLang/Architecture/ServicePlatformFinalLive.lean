import FormLang.Architecture.ServicePlatformSelected
import FormLang.Architecture.ServicePlatformResult
import FormLang.Architecture.ServicePlatformContinueGuard
import FormLang.Architecture.ServicePlatformResultMark
import FormLang.Architecture.ServicePlatformResultBytes

namespace FormLang.Architecture.ServicePlatformFinalLive
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformDma (Schedule Batch roots requests merge)
open ServicePlatformShim (Called)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformShimReturn (publish)
open ServicePlatformInitBytes (byte)
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitTail (Done)
open ServicePlatformExitReset (output)
open ServicePlatformExitRun (event)
open ServicePlatformIntRun (Event)
open BootSerialReturn (Within S)
open ServicePlatformFirstResume (Output)
open ServicePlatformRejoinEntry (Returned)
open ServicePlatformContinuePaid renaming post → afterB
open ServicePlatformExitOutcome (subtotal)
open ServicePlatformContinueKeep (memory)
open ServicePlatformContinueCall (Entered)
open ServicePlatformInvokePost (postAt)

variable {initial ram m m₂ : Bytes} {x v z y yr zr z₂ y₂ : XSt} {B k n : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch u : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {a : Event} {row : S}
  {o q out b : Output} {w : XSt} {e d : Event}

/-- B inherits the live exit gate from A's delivery, with A still retired. -/
theorem live_at (h : ServicePlatform.Handoff initial ram)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (g : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformSelected.Selected v a zr)
    (called : Entered p v zr a scratch b z₂)
    (pending : ServicePlatformResultTrace.Pending p v zr a z₂ y₂ m₂) :
    ServicePlatformExitLive.Live ram b.user (publish y₂) (postAt .b m₂) true ∧
    word (postAt .b m₂) 0x109000 = 0 := by
  have off (j : Nat) (ok : j < 0x110010 ∨ 0x113000 ≤ j) :=
    (ServicePlatformResultStatus.off pending.trace.keeps j (by
      unfold ServicePlatformResultKeep.Protected; omega)).2.2
  have same (k : Nat) (ok : k + 8 ≤ 0x110010 ∨ 0x113000 ≤ k) :
      word (postAt .b m₂) k = word (memory zr) k := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    exact off j (by omega)
  have kept (j : Nat) (key : ServicePlatformExitBytes.Key j) :=
    (off j (by unfold ServicePlatformExitBytes.Key at key; omega)).trans
      (ServicePlatformResultBytes.kept_at g done j key)
  have reg (a : Nat) (lo : 0x1010ae ≤ a) (hi : a < 0x1010b8) : postAt .b m₂ a = ram a :=
    (kept a (.inr (.inl ⟨by omega,hi,by omega⟩))).trans (ServicePlatformIntDescriptor.off _ _ _ (by omega))
  obtain ⟨idtr,desc,pc⟩ := ServicePlatformIntRead.exit_lookup h reg
    (fun a lo hi => kept a (.inr (.inr ⟨lo,hi⟩)))
  obtain ⟨root,other,md⟩ := ServicePlatformContinueGuard.record_at h c r g done
  obtain ⟨tss,cur⟩ := ServicePlatformContinueGuard.state called.resumed
  obtain ⟨ok,value⟩ := ServicePlatformInvokePost.words_at .b m₂
  have f := called.resumed.returned
  have l := pending.trace.ordered.ready
  have store (s : XSt) (src d : Nat) := (ServicePlatformInvokeRegs.control s src d).2.2.2 RSP
  have stack : (publish y₂).r RSP = 0x205000 :=
    (store _ 2 8).trans ((store _ 0 0).trans pending.outcome.ret.popped)
  have marks := ServicePlatformResultMark.marked pending.trace.keeps pending.trace.live.marks
  refine ⟨⟨f.fields.cs,f.fields.ss,f.top,stack,l.root,l.cpl,
    (same 0x101128 (by decide)).trans cur,(same 0x1010c4 (by decide)).trans tss,
    (same 0x113008 (by decide)).trans root,(same 0x113010 (by decide)).trans other,
    ?_,ok,value,l.tables,marks,kept,idtr,desc,pc⟩,
    (same 0x109000 (by decide)).trans (ServicePlatformContinueGuard.dead_at h c r g done)⟩
  rw [← same 0x113018 (by decide), ← same 0x113020 (by decide)] at md
  exact md

theorem live (h : ServicePlatform.Handoff initial ram)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (g : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : Done p x v (publish y) a row n yr zr)
    (called : Entered p v zr a scratch b z₂)
    (pending : ServicePlatformResultTrace.Pending p v zr a z₂ y₂ m₂) :
    ServicePlatformExitLive.Live ram b.user (publish y₂) (postAt .b m₂) true ∧
    word (postAt .b m₂) 0x109000 = 0 :=
  live_at h c r g (ServicePlatformSelected.project g done) called pending

#print axioms live_at
#print axioms live
end FormLang.Architecture.ServicePlatformFinalLive
