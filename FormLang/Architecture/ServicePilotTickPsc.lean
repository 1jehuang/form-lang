import FormLang.Architecture.ServicePilotTickReturn
import FormLang.Architecture.ServicePilotActiveOnly
import FormLang.Architecture.ServicePilotTickUser

namespace FormLang.Architecture.ServicePilotTickPsc
open Backend.X64 BootInterrupt
open ServicePilotActiveOnly (EmptyPSC)
open ServicePilotPrefixTimer (entry)
open ServicePilotPublishB (pilotSite)

private theorem set_empty {x p} (e : EmptyPSC p x) (i a : Nat) : EmptyPSC p (x.set i a) := e

private theorem classified {x p} (e : EmptyPSC p x) : EmptyPSC p (classify x) := by
  change EmptyPSC p (charge x)
  unfold charge
  split <;> exact e

/-- The linked timer return preserves every initially empty nonzero PSC tag. -/
theorem returned {y pc v gf irr h d left t u p}
    (r : ServicePilotTickReturn.Returned y pc v gf irr h d left)
    (ld : ServicePilotTickPath.Loaded y pc (ServicePilotTickReturn.post d) t)
    (ne : p ≠ 0) (empty : EmptyPSC p y) : EmptyPSC p (ServicePilotTickUser.user t u) := by
  have irq : EmptyPSC p (cld (entry y v gf)) := empty
  have pushed := irq.seq (BootInterrupt.regs.map .push)
  have caller : EmptyPSC p (BootSerialAccess.caller (entry y v gf)) :=
    set_empty pushed 3 ((save (entry y v gf)).m.mem current)
  have charged : EmptyPSC p h := by rw [r.charged.classified]; exact classified caller
  have args : EmptyPSC p (BootCallSite.arguments pilotSite h) := charged
  have dispatched := (args.call pilotSite.returnPC).run r.dispatch.path
  have ret : EmptyPSC p ((exec1 .ret d).set 0 pilotSite.reload) := dispatched.step .ret
  have reloaded : EmptyPSC p (ServicePilotTickReturn.post d) := (ret.step (.ld 0 0)).step (.test 0)
  constructor
  · change p ≠ t.cr3 % 4096
    rw [ld.cr3, ServicePilotCallerReady.rootA_eq.2]
    exact ne
  · intro k key
    change t.psc p k key = none
    rw [ld.entered]
    simp only [ServicePilotReadyDerive.entered, X86.step]
    split
    · exact reloaded.2 k key
    · unfold X86.pscInv
      split
      · rfl
      · exact reloaded.2 k key

#print axioms returned
end FormLang.Architecture.ServicePilotTickPsc
