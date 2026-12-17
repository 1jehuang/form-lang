import FormLang.Architecture.ServiceResidentWeaveContext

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
open ServicePilotRetirement
open Guest.Low.Wrapper (response)

variable {ram mem : Bytes} {q : Request} {u v : St} {c next z out x y : XSt}

/-- Determinism of the delivered caller state in the fixed 64-bit projection. -/
theorem unique_result {gf : Nat → Nat} (r : Completed resident q x z v mem gf out)
    (p : Completed resident q x z v mem gf y) : out = y := by
  obtain ⟨w, run, ret, finish⟩ := r.returned.reset
  obtain ⟨w', run', _, finish'⟩ := p.returned.reset
  obtain ⟨rfl, _⟩ := ret_det ret run run'
  exact (Prod.mk.inj (Option.some.inj (finish.symm.trans finish'))).2

/-- Only the request must agree for the two canonical reply registers. -/
theorem same_reply {gf gf' : Nat → Nat} (r : Completed resident q x z v mem gf out)
    (p : Completed resident q c next u ram gf' y) : out.r 0 = y.r 0 ∧ out.r 2 = y.r 2 := by
  have eq := r.returned.answer.trans p.returned.answer.symm
  rcases r.returned.canonical with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rcases p.returned.canonical with ⟨d,e⟩ | ⟨d,e⟩ <;>
    simp [response, a, d] at eq ⊢
  · exact b.trans e.symm
  · simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt e] using congrArg UInt8.toNat eq

#print axioms unique_result
#print axioms same_reply

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
