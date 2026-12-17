import FormLang.Architecture.ServiceResidentWeavePaid
import FormLang.Architecture.ServiceResidentWeaveProtected
import FormLang.Architecture.ServiceResidentWeaveRefusal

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
open ServiceResidentWipe.Scrub (Text direct_link refusal)
open ServicePilotRestoreRaw (raw)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {nonce : Nat} {item : Sys.KResident.Entry} {rep : Resume.Report} {stop : XSt}
  {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- A handler refusal on this mixed path uses its own final RAM. Unview
only re-encodes the table pages. It does not replay the activation or
restore the memory that a checked device was allowed to modify. -/
theorem Paid.shutdown (call : Paid (rep := rep) pulses answers nonce item job)
    (path : Play ram dev.setup (Interrupt.start dev.setup rep.target.cpu q u) ps h ds)
    {irr : Nat → Bool} (gate : Expiration.AtGate ram dev.setup h irr stop) :
    Expiration.Shutdown ram (history pulses ps) (answers ++ ds) nonce item rep stop := by
  obtain ⟨paidHere,txt,seen⟩ := call.kept path
  have l := path.live (Live.of_visit job)
  obtain ⟨ext,high,ready⟩ := refused l gate
  have held := paidHere.frame (y := stop) call.owner high
  have stopped : Text (bytes stop) := by
    apply txt.move
    exact refusal l.safe.ready gate.1 gate.2.1 gate.2.2
  have atStop := seen.also ext.byte
  let old := rep.target.cpu.m.mem
  have same (p : Nat) (off : ¬ ServicePilotKeptMasked.Masked p) :
      (raw stop old).m.mem p = stop.m.mem p := ServicePilotRestoreRaw.off _ _ off
  have restored : Outside stop (raw stop old) := by
    intro p hp
    apply same
    unfold reserved at hp
    unfold ServicePilotKeptMasked.Masked
    omega
  have atRaw := atStop.also restored.byte
  refine ⟨call.debit,held,held.frame call.owner ?_,atStop,direct_link stopped,
    ServiceResidentBus.certify ⟨direct_link (stopped.move ?_),ready old⟩,
    atRaw.exterior,atRaw.replies⟩
  · intro p hp
    exact same p (by unfold ServicePilotKeptMasked.Masked; omega)
  · intro p hp
    unfold ServiceResidentWipe.Scrub.Site at hp
    exact same p (by unfold ServicePilotKeptMasked.Masked; omega)

#print axioms Paid.shutdown

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
