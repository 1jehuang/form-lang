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
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}

theorem Live.controller (l : Live cl a) (eq : a.index = n) (p : Nat) (lo : 0x117000 ≤ p) :
    a.cpu.m.mem p = (put (bytes a.cpu) (entryState s c q u)).m.mem p := by
  obtain ⟨h, m, pre, rfl⟩ := l.witness
  change h.index = n at eq
  obtain ⟨_, last, run, result⟩ := pre.1.remaining
  rw [eq, Nat.sub_self] at run
  change some (h.pc, h.cpu) = some (0x2001a1, last) at run
  obtain ⟨_, cpuEq⟩ := Prod.mk.inj (Option.some.inj run)
  subst last
  have same : h.cpu.m.mem p = (entryState s c q u).m.mem p := by
    apply Eq.trans _ (cl.execution.run.preserved p (by omega))
    rcases result with quiet | sync
    · rw [quiet]; rfl
    · exact sync.controller p lo
  calc
    _ = (put (bytes (put m h.cpu)) (put m h.cpu)).m.mem p := by rw [Burst.put_self]; rfl
    _ = _ := by
      rw [Burst.twice]
      simp only [paint, put, Burst.machine, Burst.merge, same]

#print axioms Live.controller
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
