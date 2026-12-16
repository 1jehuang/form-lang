import FormLang.Architecture.ServiceResidentSubmitOpening

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)
open ServiceResident.Grant (offered Verified)
open Traffic (Walk receive)
open Sys.KResident.Review (Book)

/-- Projected instructions from enrollment through the first live submission. -/
def elapsed (h : Header) (b : Batch) (p : S) (lo hi k : Nat) :=
  Enroll.price p.reads h + Mask.acceptedCost (lo-p.reads) (hi-lo) + price b hi k

/-- The low mask poll can wait, so the upper bound retains the mask sample count. -/
structure Charge (h : Header) (b : Batch) (p : S) (lo hi k : Nat) : Prop where
  lower : 2115 + 234*h.accounts.length + work b.packets ≤ elapsed h b p lo hi k
  upper : elapsed h b p lo hi k ≤ 36848033898 + 8*(hi-p.reads)
  exact : elapsed h b p lo hi k = 2115 + 234*h.accounts.length + work b.packets ↔
    p.reads = 30 + 16*h.accounts.length ∧ lo = p.reads+1 ∧ hi = lo+1 ∧
    k = hi + (packets b.packets).length

theorem charge {ram x f st d j h b bs t u n p lo hi irq v k y r}
    (a : Done.Bus.Search ram x f st d j h (b::bs) t u n p lo hi)
    (c : Mask.Continued ram x f st d j h (b::bs) t u n p lo hi irq v)
    (o : Opening ram x h b st d v k) (l : Loaded ram x h b st d v k y r) :
    Charge h b p lo hi k := by
  have packet := l.charge o.valid
  rw [c.cursor] at packet
  obtain ⟨_, packetMax, packetEq⟩ := packet
  have packetMin : 119 + work b.packets ≤ price b hi k := Nat.le_add_right _ _
  have headerMin := a.header.start.minimum
  have headerMax := a.header.start.maximum
  have headerEq := a.header.start.latency.2.2
  obtain ⟨maskMin, maskEq, maskMax⟩ := a.check.cost
  constructor
  · unfold elapsed
    omega
  · unfold elapsed
    omega
  · rw [← headerEq, ← and_assoc (b := hi = lo+1), ← maskEq, ← packetEq]
    unfold elapsed
    omega

#print axioms charge

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
