import FormLang.Architecture.ServicePlatformSelected
import FormLang.Architecture.ServicePlatformExitOutcome
import FormLang.Architecture.ServicePlatformContinueFrame
import FormLang.Architecture.ServicePlatformContinueCode
import FormLang.Architecture.ServicePlatformContinuePaid
import FormLang.Architecture.ServicePlatformContinueRecord
import FormLang.Architecture.ServicePlatformContinueText

/-! Restore the interrupted B frame from the machine selected by A's
terminal dispatch. The reference continuation fixes registers only. The
four instruction bytes and the intact B request come from this RAM. -/
namespace FormLang.Architecture.ServicePlatformContinueEntry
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

variable {initial ram m : Bytes} {x v z y yr zr : XSt} {B k n : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch u : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {a : Event} {row : S}
  {o q out : Output} {w : XSt} {e d : Event}

/-- B used its initial frame on the first switch. Now its saved PC is
0x200002 and its GPRs are those observed by this same yield pair. -/
theorem enter_at (h : ServicePlatform.Handoff initial ram)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (g : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformSelected.Selected v a zr) :
    ∃ b, Returned (output zr) scratch b true ∧
      ∀ mem, Guest.Shim.resume (BootSecondEntry.user staged mem) b.user =
        {p.d.guest.x with m := {p.d.guest.x.m with mem := mem}} := by
  let f := byte (output zr)
  have s : ServicePlatformPeerSetup.Setup f (output zr) true :=
    ServicePlatformPeerSetup.selected true
      ⟨ServicePlatformSelected.tables g done,ServicePlatformContinueCode.code_at h g done,fun _ _ => rfl⟩
      (ServicePlatformContinueRecord.root_at h c r g done) done.root
      done.selected
  obtain ⟨_,_,_,_,_,_,_,_,_,link,_,cmp,_⟩ := c.resumed.joined ram
  have cert := (ServicePlatformSnapshot.admitted h ram).1
  have tail := link.2.2.2.1
  have run := tail.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ip,init⟩ := ServicePlatformRejoinFrame.resumed_at true cert tail.2.1 tail.2.2.2.1
    (ServicePlatformContinueFrame.guest_hold link) run
  have read := ServicePlatformContinueText.switched (ServicePlatformContinueText.text_at r g done)
  have gd := ServicePlatformContinueCode.gdt_at g done
  obtain ⟨b,ret,view⟩ := ServicePlatformRejoinEntry.restore true h cert s
    (fun j lo hi => (s.live.kept.gdt j lo hi).trans (gd j lo hi))
    (ServicePlatformContinueText.shim read) (ServicePlatformContinueFrame.retained_at link cmp done.saved)
    run ip init
  refine ⟨b,ret,?_⟩
  rw [view]
  exact ServicePlatformRejoinGuest.second_rebase link b.ram (BootRestore.view b.cpu true scratch).mem

theorem enter (h : ServicePlatform.Handoff initial ram)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (g : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : Done p x v (publish y) a row n yr zr) :
    ∃ b, Returned (output zr) scratch b true ∧
      ∀ mem, Guest.Shim.resume (BootSecondEntry.user staged mem) b.user =
        {p.d.guest.x with m := {p.d.guest.x.m with mem := mem}} :=
  enter_at h c r g (ServicePlatformSelected.project g done)

structure Resumed (p : ServiceRun.Pair staged B lsr) (v zr : XSt) (a : Event) (scratch : St)
    (b : Output) : Prop where
  returned : Returned (output zr) scratch b true
  registers : ∀ mem, Guest.Shim.resume (BootSecondEntry.user staged mem) b.user =
    {p.d.guest.x with m := {p.d.guest.x.m with mem := mem}}
  fetch : ServicePlatformRejoinFetch.fetch b = some (.load 7 0,4,afterB (byte (output zr)))
  tables : ServicePlatformUserTables.Tables (afterB (byte (output zr)))
  text : ServicePlatformInvokeText.Text (afterB (byte (output zr)))
  held : Sys.KBootQuota.Held (ServicePlatformIntQuota.view (afterB (byte (output zr)))) true 1 false
  wiped : ∀ j, Sys.KBootPages.privateByte .a j → afterB (byte (output zr)) j = 0
  peer : ∀ j, Sys.KBootPages.privateByte .b j → afterB (byte (output zr)) j = ServicePlatformShim.memory v j
  exterior : ∀ j, ¬ ServicePlatform.reserved j → afterB (byte (output zr)) j = a.ram j
  page : ∀ j, j < 512 → word (afterB (byte (output zr))) (Placement.dataPA .b + 8*j) =
    Sys.KBootPages.entry staged (Sys.KBootPages.root .b + 4) j

theorem resume_at (h : ServicePlatform.Handoff initial ram)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (g : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformSelected.Selected v a zr) :
    ∃ b, Resumed p v zr a scratch b := by
  obtain ⟨b,ret,regs⟩ := enter_at h c r g done
  obtain ⟨read,tables⟩ := ServicePlatformRejoinFetch.instruction (o := b) .b ret.switched.root
    ret.fields.user ret.pc ret.shim ret.tables
  obtain ⟨wiped,peer,ext⟩ := ServicePlatformContinuePaid.kept_at g done
  have text := ServicePlatformContinueText.switched (ServicePlatformContinueText.text_at r g done)
  refine ⟨b,ret,regs,?_,?_,ServicePlatformContinueText.fetched text,
    ServicePlatformContinuePaid.held_at g done,wiped,peer,ext,?_⟩
  · rw [afterB,← ret.bytes]; exact read
  · rw [afterB,← ret.bytes]; exact tables
  · intro j small
    refine Eq.trans (ServicePlatformYieldState.agree ?_) (c.finalPages .b j small)
    intro k lo hi
    apply peer
    simp only [Sys.KBootPages.privateByte,Sys.KBootPages.root,Placement.dataPA] at lo hi ⊢
    omega

theorem resume (h : ServicePlatform.Handoff initial ram)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (g : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : Done p x v (publish y) a row n yr zr) :
    ∃ b, Resumed p v zr a scratch b :=
  resume_at h c r g (ServicePlatformSelected.project g done)

#print axioms enter_at
#print axioms enter
#print axioms resume_at
#print axioms resume
end FormLang.Architecture.ServicePlatformContinueEntry
