import FormLang.Architecture.ServiceResidentExpirationOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed start events elapsed)

variable {ram : Bytes} {q : Request} {x out result : XSt} {i n nonce : Nat}
  {f : Controller.Inputs} {item : Entry} {rep : Resume.Report}

/-- The staged CPU retains the actual charged bank and the original serial and nonce. -/
theorem debit (act : Resume.Work ram f nonce i x item rep)
    (jump : Resume.Jump ram (f i) x item rep q out result n) :
    ServiceResident.Debit nonce rep.after item rep.target.cpu := by
  obtain ⟨_, _, call⟩ := act.settled.projected
  have hand := jump.call.call
  have hi := act.settled.issue.parsed.row.owner
  have held : Admission.Holds rep.after rep.target.cpu :=
    act.settled.entered.1.transport fun p lo bound => hand.frame _ (by omega) (.inl bound)
  have low (p : Nat) (lo : 0x11b020 ≤ p) (lt : p < 0x11b800) :
      rep.target.cpu.m.mem p = x.m.mem p :=
    (hand.frame p lo (.inl (by omega))).trans
      ((act.settled.issue.mirror p (by omega) (by omega)).trans (Admission.frame x hi p (.inl lt)))
  exact ⟨held, (held _ hi).trans call.balance.symm,
    by rw [low _ (by decide) (by decide), call.before.seq, call.number],
    (low _ (by decide) (by decide)).trans call.before.boot⟩

#print axioms debit
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
