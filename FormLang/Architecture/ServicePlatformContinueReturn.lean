import FormLang.Architecture.ServicePlatformContinueCall
import FormLang.Architecture.ServicePlatformShimPair
import FormLang.Architecture.ServicePlatformShimRetFrame

/-! The warm B projection starts at the live translated CALL. Compare it
with the actual second lane, not a new request chosen after A's retirement.
These 62 steps exclude RET and the word publication effects. -/
namespace FormLang.Architecture.ServicePlatformContinueReturn
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte)
open ServicePlatformContinuePaid renaming post → afterB
open ServicePlatformContinueEntry (Resumed)
open ServicePlatformContinueKeep (memory)
open ServicePlatformContinueCall (Entered)
open ServicePlatformShimReturn (Published publish)

variable {B : Nat} {lsr : Nat → Nat} {p : ServiceRun.Pair staged B lsr} {v zr : XSt}
  {a : Event} {scratch : Sys.X86Trap.St} {b : Output}
  {z y : XSt}

structure Outcome (zr z y : XSt) : Prop where
  run : Published z y 62 .b
  ret : Guest.RetAccess.Return .b y
  root : y.m.cr3 = z.m.cr3
  saved : ∀ i j, j < 22 → (publish y).m.mem (BootInterrupt.frame i+8*j) =
    word (byte (output zr)) (BootInterrupt.frame i+8*j)
  ledger : ∀ j, ServiceLoaderTrace.QuotaKey j → (publish y).m.mem j = word (byte (output zr)) j
  held : Sys.KBootQuota.Held (fun j => (publish y).m.mem (8*j)) true 1 false
  wiped : ∀ j, Sys.KBootPages.privateByte .a j → byte (publish y) j = 0

theorem finish (c : Entered p v zr a scratch b z) : ∃ y, Outcome zr z y := by
  obtain ⟨y,n,pub⟩ := ServicePlatformShimReturn.execute_at .b c.entry c.write c.ptr c.ret
  have eq : n = 62 := ServicePlatformShimPrice.price_at .b c.entry pub.path
  subst n
  obtain ⟨ret,root⟩ := ServicePlatformShimRet.returned_at .b c.entry c.ret pub
  obtain ⟨saved,ledger⟩ := ServicePlatformShimRetFrame.frame_at .b pub c.write c.ptr
  refine ⟨y,pub,ret,root,?_,?_,ServicePlatformShimRetFrame.held_at .b pub c.write c.ptr c.words c.held,
    ServicePlatformShimRetFrame.clean pub c.words c.wiped⟩
  · intro i j hj
    exact (saved i j hj).trans ((congrFun c.words _).trans (ServicePlatformContinueKeep.saved zr i j hj))
  · intro j key
    exact (ledger j key).trans ((congrFun c.words j).trans (ServicePlatformContinueKeep.ledger zr j key))

theorem every_return (c : Entered p v zr a scratch b z) {n : Nat}
    (run : XSteps Invoke.program 0 z Guest.Low.Wrapper.exitPC y n) : n = 62 ∧ Outcome zr z y := by
  obtain ⟨_,r⟩ := finish c
  obtain ⟨rfl,rfl⟩ := ret_det Guest.Low.Wrapper.terminal run r.run.path
  exact ⟨rfl,r⟩

theorem matched (p : ServiceRun.Pair staged B lsr) (r : Outcome zr z y) :
    let viewed := publish y
    let original := publish p.d.guest.z
    viewed.m.mem (Placement.dataPA .b) = original.m.mem (Placement.dataPA .b) ∧
    viewed.m.mem (Placement.dataPA .b + 8) = original.m.mem (Placement.dataPA .b + 8) ∧
    Guest.Call.result .b viewed = Guest.Call.result .b original ∧ p.d.guest.n = 62 := by
  have ref := ServicePlatformShimPair.second p
  exact ⟨r.run.ok.trans ref.ok.symm,r.run.value.trans ref.value.symm,
    r.run.result.trans ref.result.symm,(ServicePlatformShimPair.pair p).2.1⟩

#print axioms finish
#print axioms every_return
#print axioms matched
end FormLang.Architecture.ServicePlatformContinueReturn
