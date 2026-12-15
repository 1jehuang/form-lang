import FormLang.Architecture.ServicePilotPeerIdle
import FormLang.Architecture.ServicePilotTickOperand
import FormLang.Architecture.ServicePilotTickCharge
import FormLang.Architecture.ServicePilotTickDispatch
import FormLang.Architecture.ServicePilotTickPath
import FormLang.Architecture.ServicePilotTickIret

/-! A continuing unshadowed IRQ0 instead of the next live Invoke instruction.
The reference history selects the call, not its outcome after interruption.
The linked resume path and register restore read the same reloaded machine.
These are complementary projections, not two successive IRETs. The model
assumes successful delivery and supervisor accesses as in PrefixTimer.
No physical EOI, elapsed time or post-return guest trace is implied. -/
namespace FormLang.Architecture.ServicePilotTickReturn
open Backend.X64 Sys.KService
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open BootPair (token)
open BootInterrupt (save)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPublishB (pilotSite)
open ServicePilotHistory (Schedule History expected)
open ServicePilotBootWindow (start inputsOf)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotPrefixTimer (Prefix Delivered view entry)

abbrev post (z : XSt) := BootCallSite.reload pilotSite z

structure Returned (y : XSt) (pc : Nat) (v : St) (gf : Nat → Nat) (irr : Nat → Bool)
    (h z : XSt) (left : Nat := 2) : Prop where
  delivered : Delivered y v gf irr
  charged : ServicePilotTickCharge.Charged (entry y v gf) h left
  dispatch : ServicePilotTickDispatch.Result h z
  retained : BootRestore.Retained false (save (entry y v gf)) (post z)
  budget : (post z).m.mem (token false + 40) = left
  idle : (post z).m.mem 0x113000 = 0
  record : (post z).m.mem (token false + 8) = Sys.KBootPages.jobCR3 pilot .a
  selected : BootTSS.resumeAt pilot ((post z).r 0) = some (BootTSS.planned pilot false)
  loaded : ∃ t, ServicePilotTickPath.Loaded y pc (post z) t
  restored : ∀ scratch, ∃ out, ServicePilotTickRestore.Restored y pc (post z) scratch out ∧
    ServicePilotTickIret.Allowed out

variable {mem ram : Bytes} {u : St} {y : XSt} {pc k : Nat}

/-- No caller-supplied frame, root value, dispatch path or IRET premises. -/
theorem resume {credit : Nat} (p : ServicePilotPrefixTimer.IRQReady mem u y pc credit) (idle : y.m.mem 0x113000 = 0)
    (more : 1 < credit) (bound : credit < W64)
    (gf : Nat → Nat) (irr : Nat → Bool) (raised : irr 0 = true) :
    ∃ h z, Returned y pc (view mem u y pc) gf irr h z (credit-1) := by
  have d := p.deliver gf irr raised
  obtain ⟨h,ch⟩ := ServicePilotTickCharge.resume p d idle more bound
  obtain ⟨z,dis⟩ := ServicePilotTickDispatch.run ch.ready ch.alone
  have frame : BootRestore.Retained false (save (entry y (view mem u y pc) gf)) (post z) :=
    fun i hi => (dis.retained i hi).trans (ch.retained i hi)
  have record : (post z).m.mem (token false + 8) = Sys.KBootPages.jobCR3 pilot .a :=
    dis.record.trans (ch.record.trans p.job)
  refine ⟨h,z,d,ch,dis,frame,dis.budget.trans ch.budget,dis.peer.trans ch.alone,record,
    ?_, ServicePilotTickPath.load p d frame dis.selected record, ?_⟩
  · rw [post, dis.selected]; exact p.selected
  · intro scratch
    obtain ⟨out,r⟩ := ServicePilotTickRestore.restore p d frame scratch
    exact ⟨out,r,ServicePilotTickIret.check p r⟩

theorem run_more {credit : Nat} (p : Prefix mem u y pc k credit) (idle : y.m.mem 0x113000 = 0)
    (more : 1 < credit) (bound : credit < W64)
    (gf : Nat → Nat) (irr : Nat → Bool) (raised : irr 0 = true) :
    ∃ h z, Returned y pc (view mem u y pc) gf irr h z (credit-1) :=
  resume p.irq idle more bound gf irr raised

theorem run (p : Prefix mem u y pc k) (idle : y.m.mem 0x113000 = 0)
    (gf : Nat → Nat) (irr : Nat → Bool) (raised : irr 0 = true) :
    ∃ h z, Returned y pc (view mem u y pc) gf irr h z :=
  run_more p idle (by decide) (by decide) gf irr raised

variable {x w mid last : XSt} {f : Schedule} {es : List Sys.KServiceMailbox.Event}
  {l : Nat} {as bs : List Request} {q : Request}

/-- Select any paid invocation in a boot and any point after CALL through
pending RET. B's disabled slot follows from reset and the preceding history,
including when the serial window eventually stops without its last echo. -/
theorem at_call (boot : ServicePilotBootWindow.Prefix ram x f es w mid last k l)
    (pick : inputsOf es = as ++ q :: bs) :
    let s := f as.length
    ∃ prev next a b c u z out m,
      History ram f 0 (start ram x w) as (as.map expected) prev a ∧
      SafeCall ram s prev q next b u z out m ∧
      History ram f (as.length+1) next bs (bs.map expected) last c ∧ k+l = a+(b+c) ∧
      ∀ {pc y j}, ServicePilotLiveDecode.Trace 0x200030
        (ServicePilotCallWarm.post (entryState s prev q u)) pc y j →
        ∀ irr : Nat → Bool, irr 0 = true →
          ∃ h r, Returned y pc (view (load pilot ram) u y pc) s.gf irr h r := by
  obtain ⟨prev,next,a,b,c,u,z,out,m,left,call,right,total,_⟩ :=
    ServicePilotInvokeSafety.at_call boot pick
  refine ⟨prev,next,a,b,c,u,z,out,m,left,call,right,total,?_⟩
  intro pc y j seg irr raised
  have idle := (ServicePilotTickOperand.peer call seg).trans
    ((ServicePilotPeerIdle.history left).trans (ServicePilotPeerIdle.initial boot))
  exact run (call.every seg).timer idle _ irr raised

#print axioms resume
#print axioms run_more
#print axioms run
#print axioms at_call
end FormLang.Architecture.ServicePilotTickReturn
