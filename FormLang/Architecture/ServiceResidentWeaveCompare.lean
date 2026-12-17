import FormLang.Architecture.ServiceResidentWeaveHistory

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

/-- Equal DMA request histories suffice in the resident projection, even when
interrupt schedules differ. The continuation is any common DMA request list. -/
theorem compare {ram' s' c' q' next' b' u' z' o' n' a' h' pulses answers pulses' answers'}
    {cl' : SafeCall ram' s' c' q' next' b' u' z' o' n'} {ps qs ds es}
    (one : Live cl a) (two : Live cl' a') (pre : Probes ram pulses answers (bytes a.cpu))
    (other : Probes ram' pulses' answers' (bytes a'.cpu))
    (p : Play ram s a ps h ds) (r : Play ram' s' a' qs h' es) (outside : Alike ram ram')
    (same : Fence.requests pulses ++ requests ps = Fence.requests pulses' ++ requests qs)
    (zs : List (Hardware.ServiceDma.Request reserved)) :
    answers ++ ds = answers' ++ es ∧
    (Hardware.ServiceDma.run zs (bytes h.cpu)).2 = (Hardware.ServiceDma.run zs (bytes h'.cpu)).2 ∧
    Alike (Hardware.ServiceDma.run zs (bytes h.cpu)).1
      (Hardware.ServiceDma.run zs (bytes h'.cpu)).1 := by
  refine Fence.Probes.compare (p.probes one pre) (r.probes two other) outside ?_ zs
  rw [history_eq, history_eq]
  exact same

#print axioms compare

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
