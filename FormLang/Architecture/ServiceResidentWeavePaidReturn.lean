import FormLang.Architecture.ServiceResidentWeaveState

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)
open ServicePilotNormal (guest)
open ServicePilotReset (suspended)
open ServicePilotCallerFrame (before)
variable {mem : Bytes} {q : Request} {u v : St} {c w out : XSt}

/-- Fixed 64-bit projection. The exterior overlay adjusts the comparison
frame, not the reset execution. -/
theorem result {scratch : St} {gf : Nat → Nat} {b : ByteArray} (m : Bytes)
    (r : ServicePilotNormal.Started b q c scratch u)
    (done : ServicePilotRetirement.Completed b q (put m (guest b c u)) w v mem gf out) :
    (∃ t, XSteps Scrub.reset 0 (ServicePilotReset.enter (ServicePilotResetHits.prime
      (ServicePilotRetirement.callee b mem v w gf))) 28 t 11283 ∧
      ServicePilotReturn.finish b t = some (c.m.mem (c.r RSP),out)) ∧
    ServicePilotNormal.Result q (put m c) out := by
  have t := done.returned
  have saved := r.saved
  have room := saved.room
  have limit := saved.limit
  have sp := saved.sp
  have ptr : suspended (put m (guest b c u)) = suspended (before c) := by
    have fixed (x : XSt) : suspended (put m x) = suspended x :=
      Burst.inside m x.m.mem (a := 0x117010) (by unfold reserved; decide)
    have pointer (x y : XSt) (h : ∀ a, 0x117000 ≤ a → x.m.mem a = y.m.mem a) :
        suspended x = suspended y := h 0x117010 (by decide)
    exact (fixed _).trans (pointer _ _ r.prepared.controller)
  have keep (a : Nat) (lo : suspended (before c) ≤ a) (hi : a < 0x11b020) :
      (put m (guest b c u)).m.mem a = (before c).m.mem a :=
    (Burst.inside m (guest b c u).m.mem (a := a) (by unfold reserved; omega)).trans
      (r.prepared.controller a (by omega))
  obtain ⟨z,run,_,ret⟩ := t.reset
  rw [ptr,keep _ (by omega) (by omega),saved.ra] at ret
  refine ⟨⟨z,run,ret⟩,⟨?_,?_,?_,t.canonical,t.answer,t.post.arena,t.post.frame,t.post.dead⟩⟩
  · change out.r RSP = c.r RSP + 8
    rw [t.sp,ptr]; omega
  · intro k hk
    have len : ServicePilotReturn.order.length = 6 := rfl
    rw [t.regs k hk,ptr,keep _ (by omega) (by omega),saved.regs k hk]
    rfl
  · intro a ha
    change c.r RSP ≤ a at ha
    apply (t.caller a (by omega)).trans
    have eq : (guest b c u).m.mem a = c.m.mem a :=
      (r.prepared.controller a (by omega)).trans (saved.above a ha)
    change Burst.merge m (guest b c u).m.mem a = Burst.merge m c.m.mem a
    unfold Burst.merge
    rw [eq]

#print axioms result
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
