import FormLang.Architecture.ServicePilotFaultEmpty
import FormLang.Architecture.ServicePilotFaultGuard
import FormLang.Architecture.ServicePilotFaultPath

namespace FormLang.Architecture.ServicePilotFaultBoundary
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLoadedText (decodeAt)
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall attempt Private)
open ServicePilotTickRound (Path)

/-- The actual pending operand is safe. Guard probes are alternatives at
this same cut, not faults assumed to occur on the guest path. -/
structure Boundary (ram : Bytes) (q : Request) (v : St) (credit pc : Nat) (x : XSt) (k : Nat) : Prop where
  timer : ServicePilotPrefixTimer.Prefix (load pilot ram) v x pc k credit
  work : k+3 ≤ 95*q.code.length+78
  pending : ∃ i len, decodeAt (bytes x) pc = some (i,len) ∧ 0 < len ∧ pc+len ≤ 0x2001a2
  access : ∀ {i len}, decodeAt (bytes x) pc = some (i,len) →
    ∀ {wr va width}, attempt x i = some (wr,va,width) → Private x wr va width
  guard : ∀ {a}, 0x202000 ≤ a → a < 0x203000 →
    (∀ wr, (X86.xlate x.m a wr).1 = none) ∧ (ServicePilotFetchResidue.fetchStep x.m a).1 = none

theorem cover {ram s prev q next b u z out m}
    {call : SafeCall ram s prev q next b u z out m} {plan last} (h : Path call plan last) :
    ServicePilotFaultPath.Covers call plan last (Boundary ram q) := by
  refine ServicePilotFaultPath.cover h ?_ ?_
  · intro pc y k seg
    have live := call.every seg
    obtain ⟨i, len, dec, -, pos, hi, -⟩ := (call.decoded.run.every_prefix seg).next
    exact ⟨live.timer, live.work, ⟨i, len, dec, pos, hi⟩, fun d _ _ _ a => live.access d a,
      ServicePilotFaultGuard.denied live.timer.ready (ServicePilotFaultEmpty.before call seg)⟩
  · intro v credit pc y x k point
    have r := point.matched
    obtain ⟨i, len, dec, -, pos, hi⟩ := r.pending
    refine ⟨point.timer, r.work.1, ⟨i, len, dec, pos, hi⟩, ?_,
      ServicePilotFaultGuard.denied r.sync.ready (ServicePilotFaultEmpty.resumed r.sync.valid)⟩
    intro op l d wr va width a
    exact ((r.operand d).2.2 a).safe

#print axioms cover
end FormLang.Architecture.ServicePilotFaultBoundary
