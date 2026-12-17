import FormLang.Architecture.ServiceResidentBurst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServiceResidentDma (reserved)
open Interrupt (Mark Located)
open Burst (put)
open ServicePilotFetchResidue (fetchStep)
open ServicePilotOneLoad (read)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u : St}
  {c next z o : XSt} {b n : Nat} {a : Mark} {cl : SafeCall ram s c q next b u z o n}

/-- Exterior writes preserve the projected pre-dispatch prefix. -/
theorem timer (m : Bytes) (loc : Located cl a) :
    ServicePilotPrefixTimer.Prefix (load pilot ram) a.restore (put m a.cpu) a.pc a.index a.credit := by
  have p := loc.timer
  refine ⟨?_, Burst.ready m p.ready, p.cost, p.code, p.stack, p.aligned, p.selected,
    p.top, p.cs, p.ss, p.restored, p.retained, ?_, ?_, ?_, ?_, p.job⟩
  · intro i lo hi
    have f := p.fetch i lo hi
    have hc : reserved (cell i) := by unfold reserved cell; omega
    have idC := (p.fetch (cell i) (by unfold cell; omega) (by unfold cell; omega)).1
    have same : read (put m a.cpu) i = read a.cpu i := by
      simp only [ServicePilotOneLoad.read, put, fetchStep, Burst.fetch m p.ready, Burst.mapped, idC, Burst.inside _ _ hc]
      cases eq : ServicePilotFetchResidue.xfetch a.cpu.m (cell i) with
      | mk pa rest =>
        rw [eq] at idC
        change pa = some (cell i) at idC
        subst pa
        rfl
    rw [same, Burst.internal m a.cpu (by unfold reserved; omega)]
    exact ⟨by simp only [put, Burst.fetch m p.ready, Burst.mapped, f.1], f.2⟩
  · exact (Burst.inside m _ (by unfold reserved; decide)).trans p.root
  · exact (Burst.inside m _ (by unfold reserved; decide)).trans p.peer
  · exact (Burst.inside m _ (by unfold reserved; decide)).trans p.expected
  · exact (Burst.inside m _ (by unfold reserved; decide)).trans p.budget

#print axioms timer
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
