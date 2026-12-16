import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentEnrollFinish

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {x : XSt} {p : Prime.S} {c : Core}

/-- The last five stores leave the earlier RBP save and return address intact. -/
theorem Active.slots (a : Active x p c) : Prologue.Saved x (spill c).base := by
  have word {v w : Nat} (h : v = w % W64) : v % W64 = w % W64 := by
    rw [h, Nat.mod_mod]
  exact ⟨a.text.slot, word a.rbx, a.saved, word a.r12, word a.r13, word a.r14, word a.r15⟩

theorem spill_frame (c : Core) (a : Nat) (out : a < 0x11afe8 ∨ 0x11b010 < a) :
    (spill c).base.m.mem a = c.base.m.mem a := by
  simp only [spill, setM_mem, X86.upd]
  repeat first | rfl | split <;> try omega

theorem Active.exterior (a : Active x p c) (k : Nat)
    (out : k < 0x11af90 ∨ 0x11b900 ≤ k ∨ k = 0x11b400) :
    (spill c).base.m.mem k = p.mem k := by
  exact (spill_frame c k (by omega)).trans (a.mem k (by unfold Outside; omega))

#print axioms Active.slots
#print axioms spill_frame
#print axioms Active.exterior

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
