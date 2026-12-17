import FormLang.Architecture.ServiceResidentBurst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotTickCold (Fresh)
open Burst (put)

variable {x y : XSt} {left : Nat}

/-- Restore exterior RAM in the fixed 64-bit resident projection. -/
theorem fresh (m : Bytes) (r : Fresh left (put m x) y) : Fresh left x (put (bytes x) y) := by
  have restore (a : Nat) (eq : y.m.mem a = (put m x).m.mem a) :
      (put (bytes x) y).m.mem a = x.m.mem a := by
    calc
      _ = (put (bytes x) (put m x)).m.mem a := by
        change Burst.merge (bytes x) y.m.mem a = Burst.merge (bytes x) (put m x).m.mem a
        unfold Burst.merge
        rw [eq]
      _ = _ := by rw [Burst.twice, Burst.put_self]
  refine ⟨⟨r.agrees.regs, r.agrees.cf, r.agrees.zf, r.agrees.df⟩,
    Burst.ready (bytes x) r.ready, r.empty, r.key, r.job, restore _ r.record,
    restore _ r.peer, fun a h => restore a (r.controller a h), ?_, ?_,
    fun t a h => restore a (r.privateEq t a h)⟩
  · exact (Burst.inside (bytes x) y.m.mem (a := BootPair.token false + 40) (by unfold ServiceResidentDma.reserved; decide)).trans r.budget
  · exact (Burst.inside (bytes x) y.m.mem (a := 0x113000) (by unfold ServiceResidentDma.reserved; decide)).trans r.idle

#print axioms fresh
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
