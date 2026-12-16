import FormLang.Architecture.ServiceResidentBusProgress
import FormLang.Architecture.ServiceResidentBusAppend

/-! The partial computation stops when a requested CPU pulse is blocked.
External events do not themselves require progress. Replies on a failed
schedule are observed on its successful prefixes, never by undoing events. -/
namespace FormLang.Architecture.ServiceResidentBus
open BootByteWalk (Bytes)

open ServiceResidentWipe ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf renaming resident → elf
open ServicePilotLiveDecode (bytes)
open ServiceResidentPages (Ready)

variable {w : Backend.X64.XSt} {pc k : Nat} {c ie : Bool} {m n : Bytes} {f : Sense}

/-- The actual pulse runner on a specific cleanup entry. -/
def executeAt (w : Backend.X64.XSt) (pc : Nat) (ie : Bool) (f : Sense) (q : List Pulse) :=
  ServiceResidentBus.run elf f q (start pc w.r w.zf w.df ie) (bytes w)

abbrev traffic (w : Backend.X64.XSt) (q : List Pulse) :=
  ServiceResidentDma.run elf (events q) (bytes w)

theorem cut (p : Mapped w pc c k) {q : List Pulse} {u : S} {rs}
    (r : executeAt w pc ie f q = some (u,m,rs)) :
    cpu w pc ie f (bytes w) (ticks q) = some u ∧
    m = ram (traffic w q).1 u.stores ∧ rs = (traffic w q).2 := by
  rw [executeAt, factor p] at r
  obtain ⟨v,ran,eq⟩ := Option.map_eq_some_iff.mp r
  cases eq
  exact ⟨ran,rfl,rfl⟩

theorem none_iff (p : Mapped w pc c k) (ie : Bool) (f : Sense) (q : List Pulse) :
    executeAt w pc ie f q = none ↔ cpu w pc ie f (bytes w) (ticks q) = none := by
  rw [executeAt, factor p, Option.map_eq_none_iff]

theorem schedule (p : Mapped w pc c k) (ie : Bool) (f : Sense) {q r : List Pulse}
    (cost : ticks q = ticks r) (order : events q = events r) :
    executeAt w pc ie f q = executeAt w pc ie f r := by
  rw [executeAt, executeAt, factor p, factor p, cost, order]

theorem failed {q} (failure : executeAt w pc ie f q = none) (r : List Pulse) :
    executeAt w pc ie f (q ++ r) = none := by
  unfold executeAt at *
  rw [join, failure]; rfl

#print axioms cut
#print axioms none_iff
#print axioms schedule
#print axioms failed
end FormLang.Architecture.ServiceResidentBus
