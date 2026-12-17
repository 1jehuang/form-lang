import FormLang.Architecture.ServiceResidentWeaveTraffic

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
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {nonce : Nat} {item : Sys.KResident.Entry} {rep : Resume.Report} {stop : XSt}
  {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- Extend a device observation history, not an execution of the boot reader.
User and dispatch work has no external device request in this projection. -/
def history (before : List ServiceResidentBus.Pulse) (ps : List Action) :=
  before ++ (requests ps).map (fun r => ServiceResidentBus.Pulse.io (.dma r))

theorem history_eq (before : List ServiceResidentBus.Pulse) (ps : List Action) :
    Fence.requests (history before ps) = Fence.requests before ++ requests ps := by
  induction before with
  | nil =>
    unfold history
    rw [List.nil_append]
    generalize requests ps = rs
    induction rs with
    | nil => rfl
    | cons r rs ih => exact congrArg (List.cons r) ih
  | cons p before ih =>
    cases p with
    | cpu => exact ih
    | io evt => cases evt with
      | page => exact ih
      | dma r => exact congrArg (List.cons r) ih

theorem Play.probes (p : Play ram s a ps h ds) (l : Live cl a)
    (seen : Probes ram pulses answers (bytes a.cpu)) :
    Probes ram (history pulses ps) (answers ++ ds) (bytes h.cpu) := by
  obtain ⟨ext,replies⟩ := p.linked l seen
  apply Fence.probe <;> rw [Fence.baseline,history_eq]
  · exact ext
  · exact replies

theorem seed (obs : Observed (rep := rep) pulses answers job) :
    Probes ram pulses answers (bytes (Interrupt.start dev.setup rep.target.cpu q u).cpu) :=
  (obs.trace (.done (Line.refl _))).2

#print axioms history_eq
#print axioms Play.probes
#print axioms seed

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
