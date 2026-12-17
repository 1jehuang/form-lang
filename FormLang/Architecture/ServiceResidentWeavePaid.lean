import FormLang.Architecture.ServiceResidentWeaveUpper
import FormLang.Architecture.ServiceResidentWeaveLower
import FormLang.Architecture.ServiceResidentWeaveCleanupText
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
open ServiceResidentWipe.Scrub (Text)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {nonce : Nat} {item : Sys.KResident.Entry} {rep : Resume.Report} {stop : XSt}
  {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- The original occurrence supplies the ledger, instruction ranges and
boot-relative device trace. No new memory or post-IRQ premise. -/
structure Paid (pulses : List ServiceResidentBus.Pulse) (answers : List Hardware.ServiceDma.Reply)
    (nonce : Nat) (item : Sys.KResident.Entry)
    (job : Visit ram dev q rep.target.cpu out n u z next o v w) : Prop where
  owner : item.frame.owner < 16
  debit : ServiceResident.Debit nonce rep.after item rep.target.cpu
  code : Text (bytes rep.target.cpu)
  observed : Observed (rep := rep) pulses answers job

theorem paid {f : Controller.Inputs} {result : XSt}
    {visit : Visit ram (f i) q rep.target.cpu out n u z next o v w}
    (act : Resume.Work ram f nonce i x item rep)
    (jump : Resume.Jump ram (f i) x item rep q out result n) (txt : Text (bytes x))
    (obs : Observed (rep := rep) pulses answers visit) :
    Paid (rep := rep) pulses answers nonce item visit :=
  ⟨act.settled.issue.parsed.row.owner, Expiration.debit act jump, Expiration.staged act jump txt, obs⟩

/-- All actual prefixes retain the original debit and the terminal fetch
ranges. Exterior bytes may have changed any number of times. -/
theorem Paid.kept (call : Paid (rep := rep) pulses answers nonce item job)
    (path : Play ram dev.setup (Interrupt.start dev.setup rep.target.cpu q u) ps h ds) :
    ServiceResident.Debit nonce rep.after item h.cpu ∧ Text (bytes h.cpu) ∧
    Probes ram (history pulses ps) (answers ++ ds) (bytes h.cpu) := by
  have init := Live.of_visit job
  have live := path.live init
  have high (p : Nat) (lo : 0x11b020 ≤ p) (hi : p < 0x800000) :
      h.cpu.m.mem p = rep.target.cpu.m.mem p :=
    (live.upper p lo hi).trans (congrArg (fun x : XSt => x.m.mem p) job.entry.fixed)
  refine ⟨ledger call.owner call.debit high, text call.code ?_ ?_, path.probes init (seed call.observed)⟩
  · exact fun p lo hi => (path.low init p lo hi).trans (start_low job p hi)
  · exact fun p lo hi => high p (by omega) (by omega)

#print axioms paid
#print axioms Paid.kept

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
