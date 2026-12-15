import FormLang.Architecture.ServicePlatformExitFrame

namespace FormLang.Architecture.ServicePlatformContinueFrame
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open BootCallSite (reload service)
open ServicePlatformPeerEntry (Linked)
open ServicePlatformBackAgreement (Compared)
open ServicePlatformExitTail (Done)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte word_eq)
open ServicePlatformFirstData (replace)
open ServicePlatformPeerSwitch (preparedAt)
open ServicePlatformPeerEffect (finalRamAt frame_at)

variable {B lsr} {p : ServiceRun.Pair staged B lsr}
  {code x scratch gf retire o e w q irq handled dispatched user x' y' z' w' r}
  (l : Linked p code x scratch gf retire o e w q irq handled dispatched user x' y' z' w' r)

include l in
theorem guest_hold : BootRestore.Retained true (reload service z') p.a.out := by
  have tail := l.2.2.2.1
  have mem := tail.2.2.2.2.2.2.2.2.1
  intro j hj
  exact (ServicePeerRestore.retained Backend.X64StagedRun.admission p.a j hj).trans (congrFun mem _)

include l in
theorem retained_at {v z} (cmp : Compared v z')
    (saved : ∀ j, j < 22 → (output z).m.mem (BootInterrupt.frame true + 8*j) =
      word (byte v) (BootInterrupt.frame true + 8*j)) :
    let b := output z
    BootRestore.Retained true p.a.out (replace (preparedAt true b) (finalRamAt true (byte b))) := by
  intro b j hj
  have lt : j < 22 := by omega
  change word (finalRamAt true (byte b)) (0x116f50 + 8*j) = _
  refine Eq.trans ?_ ((word_eq (by change (0x116f50 + 8*j) % 8 = 0; omega)
    (saved j lt)).trans ((cmp.frame j lt).trans (guest_hold l j hj).symm))
  apply ServicePlatformYieldState.agree
  intro k lo hi
  apply frame_at true _ k _ (by omega) (by omega)
  intro tenant level hl
  have roots : Sys.KBootPages.root tenant = 259 ∨ Sys.KBootPages.root tenant = 269 := by
    cases tenant <;> decide
  omega

include l in
theorem retained {v s a t n y z} (cmp : Compared v z') (done : Done p x v s a t n y z) :
    let b := output z
    BootRestore.Retained true p.a.out (replace (preparedAt true b) (finalRamAt true (byte b))) :=
  retained_at l cmp done.retired.saved

#print axioms guest_hold
#print axioms retained_at
#print axioms retained
end FormLang.Architecture.ServicePlatformContinueFrame
