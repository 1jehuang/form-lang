import FormLang.Architecture.ServicePilotProbePoint

/-! A continuing IRQ0 at the spinner returns to the same pending bytes.
Both reload projections use the state produced by the same dispatch. -/
namespace FormLang.Architecture.ServicePilotProbeResume
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view)
open ServicePilotProbePoint (pc Point refetch)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickReturn (Returned)
open ServicePilotTickReturn renaming post → reloadState
open ServicePilotTickUser (user)
open ServicePilotRetirement (flags)
open ServicePilotAcceptStep (iopl)

structure Resumed (ram : Bytes) (u : St) (y : XSt) (left : Nat)
    (gf : Nat → Nat) (tick : Tick) (w : XSt) (a : St) : Prop where
  path : ∃ h d t, Returned y (pc 32) (view (load pilot ram) u y (pc 32)) gf tick.irr h d left ∧
    ServicePilotTickPath.Loaded y (pc 32) (reloadState d) t ∧
    ServicePilotTickRestore.Restored y (pc 32) (reloadState d) tick.scratch a ∧ w = user t a
  fresh : ServicePilotTickCold.Fresh left y w
  allowed : ServicePilotTickIret.Allowed a

theorem resume {ram x credit u y} (p : Point ram x 32 credit u y)
    (more : 1 < credit) (bound : credit ≤ 3) (gf : Nat → Nat) (tick : Tick) :
    ∃ w a, Resumed ram u y (credit-1) gf tick w a ∧ Point ram x 32 (credit-1) a w := by
  obtain ⟨h,d,r⟩ := ServicePilotTickReturn.resume p.irq p.idle more
    (Nat.lt_of_le_of_lt bound (by decide)) gf tick.irr tick.raised
  obtain ⟨t,a,ld,restore,allowed,f⟩ := ServicePilotTickCold.fresh r p.irq.ready p.key
    p.inactive tick.scratch
  let w := user t a
  have text : ServicePilotLiveDecode.Text (load pilot ram) w := by
    intro b lo hi
    exact (f.controller b (by omega)).trans (p.text b lo hi)
  have fetch := ServicePilotOneLoad.fetch text (ServicePilotTextFetch.of_empty f.ready f.empty)
  refine ⟨w,a,⟨⟨h,d,t,r,ld,restore,rfl⟩,f,allowed⟩,?_,f.idle,
    (f.controller _ (by decide)).trans p.vector,
    (f.privateEq .a _ (by decide)).trans p.data, (f.privateEq .a _ (by decide)).trans p.stack,
    ?_,f.key,fun b lo => (f.controller b lo).trans (p.controller b lo),text,fetch,refetch p fetch⟩
  · have sp : w.r RSP = y.r RSP := f.agrees.regs RSP (by decide)
    refine ⟨f.ready,p.irq.code,?_,?_,p.irq.selected,p.irq.top,restore.cs,restore.ss,
      ⟨allowed.inv.1,?_⟩,f.record.trans (p.irq.root.trans (p.irq.job.trans f.job.symm)),
      f.peer.trans p.irq.peer,f.budget,f.job⟩
    · rw [sp]; exact p.irq.stack
    · change 8 * (w.r RSP / 8) = w.r RSP
      rw [sp]; exact p.irq.aligned
    · change (flags w / 512 % 2 == 1) = true ∧ iopl (flags w) = 0
      unfold flags
      cases w.cf <;> cases w.zf <;> cases w.df <;> decide
  · intro tag ne
    have active : X86.pcid w.m = 0 := by
      rw [X86.pcid, f.job, ServicePilotSupContext.pilot_cr3]; rfl
    apply ServicePilotActiveOnly.prime_inactive (x := w) f.ready tag (by rwa [active])
    exact congrFun f.empty tag

#print axioms resume
end FormLang.Architecture.ServicePilotProbeResume
