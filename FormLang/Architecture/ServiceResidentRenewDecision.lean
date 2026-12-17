import FormLang.Architecture.ServiceResidentRenewDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KResident (done)

/-- At a post-batch mask, distinguish the nonempty search boundary from
both returns. A zero mask still has to send the current, not initial, count. -/
inductive Decision (x : XSt) (count : Nat) (st d : Status) (f : Mask.Supply) (s : S) :
    Nat → S → Prop where
  | refused {n t} (reason : Mask.Cause st d s t ∧ Mask.Clock st d f s n t) (bound : n ≤ 8*(t.reads-s.reads)+36)
      (result : Done.End x st d f s n t false) : Decision x count st d f s n t
  | search {lo t} (selected : Done.Choice st d f s lo t) (nz : Mask.pair d s ≠ 0)
      (pc : t.pc = 0x11e4c0) :
      Decision x count st d f s (Mask.acceptedCost (lo-s.reads) (t.reads-lo)) t
  | stop {lo v j ok ops t} (selected : Done.Choice st d f s lo v)
      (walk : Traffic.Walk st v.reads (Traffic.send (done count)) j ok ops)
      (result : Reply x count st d f s
        (Mask.acceptedCost (lo-s.reads) (v.reads-lo) + Done.bill st v.reads j ok ops.length) j ok ops t)
      (mem : t.base.m.mem = v.base.m.mem) : Decision x count st d f s
        (Mask.acceptedCost (lo-s.reads) (v.reads-lo) + Done.bill st v.reads j ok ops.length) t

variable {x count st d f s n t}

theorem Decision.clock (p : Decision x count st d f s n t) : Done.Clock st d f s n t := by
  cases p with
  | refused _ _ r => exact r.clock
  | search b _ pc => exact (Done.Flow.cpu b.mask.path).clock (.inr pc)
  | stop _ _ r _ => exact r.clock

def Outcome (x : XSt) (count : Nat) (st d : Status) (f : Mask.Supply) (s : S) :=
  Mask.Forever st d f s ∨ (∃ n t, Mask.Stuck st d f s n t) ∨ ∃ n t, Decision x count st d f s n t

#print axioms Decision
#print axioms Decision.clock
#print axioms Outcome

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
