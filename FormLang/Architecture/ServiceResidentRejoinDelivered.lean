import FormLang.Architecture.ServiceResidentRejoinFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open ServicePilotRetirement
open ServicePilotReset (suspended)
variable {m : Bytes} {q : Request} {v : St} {x y z out : XSt}

/-- Change only the comparison frame, retaining the actual retirement trace. -/
theorem retag {gf : Nat → Nat} (r : Completed resident q x z v m gf out)
    (c0 : Context x) (same : ∀ p, 0x117000 ≤ p → x.m.mem p = y.m.mem p) :
    Completed resident q y z v m gf out := by
  have sp : suspended x = suspended y := same 0x117010 (by decide)
  have room := c0.room
  have slot (d : Nat) : x.m.mem (suspended x + d) = y.m.mem (suspended y + d) := by
    rw [← sp, same _ (by omega)]
  have a := r.returned
  refine ⟨r.delivered, r.retired, r.terminal, r.stack,
    ⟨?_, a.post, a.sp.trans (congrArg (· + 56) sp), ?_, a.result, a.answer, a.canonical, ?_⟩⟩
  · rw [← slot 48]
    exact a.reset
  · exact fun k hk => (a.regs k hk).trans (slot (8*k))
  · intro p hp
    exact (a.caller p (by omega)).trans (same p (by omega))

#print axioms retag
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
