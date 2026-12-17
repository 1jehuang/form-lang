import FormLang.Architecture.ServiceResidentWeaveExit
import FormLang.Architecture.ServiceResidentWeaveFrame
import FormLang.Architecture.ServiceResidentWeaveOutputUnique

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

/-- The original return address and reply registers agree even though the
RAM outside the reservation, saved IRQ frame, and user history need not. -/
theorem Paid.complete (call : Paid (rep := rep) pulses answers nonce item job)
    (path : Play ram dev.setup (Interrupt.start dev.setup rep.target.cpu q u) ps h ds)
    (eq : h.index = n) :
    ∃ y, Exit (rep := rep) ram (history pulses ps) (answers ++ ds) nonce item job h y ∧
      ∀ y', Exit (rep := rep) ram (history pulses ps) (answers ++ ds) nonce item job h y' → y = y' := by
  have live := path.live (Live.of_visit job)
  obtain ⟨debit,code,seen⟩ := call.kept path
  obtain ⟨y,done⟩ := live.finish eq
  have ep := live.endpoint eq
  obtain ⟨ext,low,high⟩ := frame (context job.call _) ep done
  rw [job.entry.entry] at ep done
  obtain ⟨_,ref⟩ := job.entry.uninterrupted
  obtain ⟨target,ok⟩ := result (bytes h.cpu) ref.start done
  refine ⟨y, ⟨eq,ep,done,target,ok,same_reply done job.completed,
    ledger call.owner debit (fun p lo _ => high p lo), text code ?_ ?_, ext,
    seen.also ext.byte⟩,fun _ again => unique_result done again.done⟩
  · exact fun p _ hi => low p hi
  · exact fun p lo _ => high p (by omega)

#print axioms Paid.complete

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
