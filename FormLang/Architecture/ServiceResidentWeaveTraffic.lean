import FormLang.Architecture.ServiceResidentWeaveSwitch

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

theorem Play.traffic {ps ds} (path : Play ram s a ps h ds) (l : Live cl a) :
    let io := Hardware.ServiceDma.run (requests ps) (bytes a.cpu)
    Alike io.1 (bytes h.cpu) ∧ ds = io.2 := by
  induction path with
  | nil => exact ⟨fun _ _ => rfl, rfl⟩
  | @cons a t h ds ps e es step _ ih =>
    have tail := ih (step.live l)
    have quiet (same : Outside a.cpu h.cpu) :
        let io := Hardware.ServiceDma.run (requests ps) (bytes a.cpu)
        Alike io.1 (bytes e.cpu) ∧ es = io.2 := by
      obtain ⟨ext, replies, _⟩ := same.byte.traffic (requests ps)
      exact ⟨fun p hp => (tail.1 p hp).trans (ext p hp), tail.2.trans replies⟩
    cases step with
    | cpu run => exact quiet (l.cpu run).2
    | irq _ _ sw => exact quiet (outside sw l.safe.ready)
    | io r =>
      simp only [paint, (Burst.writeback r a.cpu).1] at tail
      exact ⟨tail.1, congrArg (List.cons _) tail.2⟩

theorem Play.linked {ps ds pulses answers} (path : Play ram s a ps h ds) (l : Live cl a)
    (seen : Probes ram pulses answers (bytes a.cpu)) :
    let hist := Hardware.ServiceDma.run (Fence.requests pulses ++ requests ps) ram
    Alike hist.1 (bytes h.cpu) ∧ answers ++ ds = hist.2 := by
  obtain ⟨ext, replies, _⟩ := seen.test (requests ps)
  obtain ⟨post, eq⟩ := path.traffic l
  exact ⟨fun p hp => (post p hp).trans (ext p hp),
    (congrArg (answers ++ ·) eq).trans replies⟩

#print axioms Play.traffic
#print axioms Play.linked
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
