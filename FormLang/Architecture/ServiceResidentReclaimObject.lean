import FormLang.Architecture.ServiceResidentReclaimDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open Scrub (resetBytes)

/-- The complete 29-instruction callee in the first load segment. This is
an observation of physical RAM, not a hypothesis about the file alone. -/
def Object (m : Prime.Mem) : Prop :=
  ServiceLoader.block (Prime.image m) 0x1006c0 100 = resetBytes

theorem Object.keep {m m' : Prime.Mem} (obj : Object m)
    (same : ∀ a, a < 0x101000 → m' a = m a) : Object m' := by
  refine Eq.trans ?_ obj
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [same _ (by omega)]

theorem Object.scheduled {x y} (obj : Object x.m.mem) (frame : Scheduler.Frame x y) :
    Object y.m.mem := obj.keep fun a lt => ServiceResidentWipe.Scrub.scheduled frame a (.inl lt)

#print axioms Object.keep
#print axioms Object.scheduled

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
