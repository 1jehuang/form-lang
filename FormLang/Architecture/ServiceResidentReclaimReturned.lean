import FormLang.Architecture.ServiceResidentReclaimDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

open ServiceResidentReset (resume reload site resident_check decoded)

theorem reloaded {x w z} (r : AtRet x w) (e : resume resident w = some z) :
    z = reload site (exec1 .ret w) := by
  rw [resume, ite_eq_left (by simp [resident_check, r.target]), decoded resident_check] at e
  exact (Option.some.inj e).symm

/-- RET itself only increments RSP in this projection. The permitted slot
read is certified separately by `r.slot` in the input witness. -/
theorem returned {x w} (pre : Ready x) (r : AtRet x w) (text : Code x.m.mem) :
    Code (exec1 .ret w).m.mem ∧ Warm (exec1 .ret w) ∧ Stack (exec1 .ret w) ∧
    (exec1 .ret w).r RSP = x.r RSP := by
  obtain ⟨z, e, live⟩ := r.reloaded resident_check pre
  rw [reloaded r e] at live
  have sp : (exec1 .ret w).r RSP = x.r RSP := live.sp
  have lo := pre.lo
  have hi := pre.hi
  have slotText : Code (X86.xlate w.m (w.r RSP) false).2.2.2 := by
    rw [r.slot]
    exact text.keep fun a l h => r.frame a (by unfold Written; omega)
  rw [r.slot] at slotText
  refine ⟨slotText, ⟨?_, fun a l h wr => r.stable.hit (pre.data a l h wr)⟩, ?_, sp⟩
  · intro a l h wr
    rw [sp] at l h
    exact r.stable.hit (pre.stack a l h wr)
  · exact ⟨sp.symm ▸ lo, by rw [sp]; exact hi, by rw [sp]; exact pre.align⟩

#print axioms returned
#print axioms reloaded

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
