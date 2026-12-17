import FormLang.Architecture.ServiceResidentWeavePaid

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
open ServicePilotRetirement
variable {mem : Bytes} {q : Request} {v : St} {x z out : XSt}

theorem frame {gf : Nat → Nat} (ctx : Context x) (ep : Endpoint resident q x z)
    (done : Completed resident q x z v mem gf out) :
    Outside z out ∧ (∀ p, p < 0x101000 → out.m.mem p = z.m.mem p) ∧
    ∀ p, 0x11b020 ≤ p → out.m.mem p = z.m.mem p := by
  have low := ServiceResidentWipe.Scrub.at_low resident_checks ctx ep done
  have high (p : Nat) (hp : 0x11b020 ≤ p) : out.m.mem p = z.m.mem p := by
    have limit := ctx.limit
    exact (done.returned.caller p (by omega)).trans (ep.controller p (by omega)).symm
  refine ⟨?_, low, high⟩
  intro p hp
  unfold reserved at hp
  by_cases h : p < 0x101000
  · exact low p h
  · exact high p (by omega)

#print axioms frame
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
