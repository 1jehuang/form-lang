import FormLang.Architecture.ServicePlatformSelected

namespace FormLang.Architecture.ServicePlatformContinueText
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformInitBytes (byte)
open ServicePlatformInvokeText (Text)
open ServicePlatformShimReturn (publish)

theorem text_at {ram x v u z y m gf a zr B lsr} {p : ServiceRun.Pair staged B lsr}
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v u (publish y) (ServicePlatformInvokePost.post m) gf a)
    (done : ServicePlatformSelected.Selected v a zr) :
    Text (byte (ServicePlatformExitReset.output zr)) := by
  intro j lo hi
  rw [done.off j (by omega) (by omega) (by omega) (by omega) (by omega),
    ServicePlatformExitSample.off g.live g.normal j (by omega)]
  exact r.trace.ordered.ready.text j lo hi

theorem text {ram x v u z y m gf a t n yr zr B lsr} {p : ServiceRun.Pair staged B lsr}
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v u (publish y) (ServicePlatformInvokePost.post m) gf a)
    (done : ServicePlatformExitTail.Done p x v (publish y) a t n yr zr) :
    Text (byte (ServicePlatformExitReset.output zr)) :=
  text_at r g (ServicePlatformSelected.project g done)

theorem switched {b : Bytes} (l : Text b) : Text (ServicePlatformPeerEffect.finalRamAt true b) := by
  intro j lo hi
  refine (ServicePlatformPeerEffect.frame_at true b j ?_ (by omega) (by omega)).trans (l j lo hi)
  intro t k hk
  cases t <;> simp only [Sys.KBootPages.root] <;> omega

theorem fetched {b : Bytes} (l : Text b) : Text (ServicePlatformRejoinFetch.post b .b) := by
  intro j lo hi
  have keep (m : Bytes) := ServicePlatformPeerFetch.off m .b j (by simp only [Sys.KBootPages.root]; omega)
  unfold ServicePlatformRejoinFetch.post
  iterate 4 rw [keep]
  exact l j lo hi

theorem shim {b : Bytes} (l : Text b) : ServiceLoader.block b 0x200000 80 = Guest.Shim.expected := by
  refine Eq.trans ?_ ((ServiceLoader.code staged_receipt b).2.trans
    (eq_of_beq Backend.X64StagedPolicy.staged_shim))
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext j
  rw [ServiceLoader.byte staged_receipt, ite_eq_left (by omega)]
  exact l _ (by omega) (by omega)

#print axioms text_at
#print axioms text
#print axioms switched
#print axioms fetched
#print axioms shim
end FormLang.Architecture.ServicePlatformContinueText
