import FormLang.Architecture.ServiceResidentEnrollRow
import FormLang.Architecture.ServiceResidentEnrollMaskFrame
import FormLang.Architecture.ServiceResidentEnrollStage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

def entered (c : Core) (m : Nat) :=
  saved (Field.mask.copies {c with sp := 0x11af90, di := 0x11afcc} (putLE 2 m)) m

/-- Allocation, two mask reads and the guard in the fixed 64-bit projection. -/
theorem mask {x p} {c : Core} (a : Frame x p {c with sp := 0x11af90, di := 0x11afcc})
    (sp : c.sp = 0x11b018) (bp : c.bp = x.r 5 % W64) {m : Nat} (fit : m < 2^16) :
    Segment x p c 0x11e265 (Traffic.receive (putLE 2 m)) 22
      (if m = 0 then 0x11e2f3 else 0x11e2ce)
      (fun u => Row x p m 0 u ∧ u = entered c m ∧
        ∀ k, 0x11b400 ≤ k → u.base.m.mem k = c.base.m.mem k) := by
  let v := {c with sp := 0x11af90, di := 0x11afcc}
  have len : (putLE 2 m).length = 2 := putLE_length _ _
  have ne : putLE 2 m ≠ [] := fun h => by simp [h] at len
  have span : Field.mask.Span v (putLE 2 m).length := by
    rw [len]; exact ⟨rfl, Nat.le_refl _, rfl⟩
  have reads := Field.segment (x := x) (p := p) a.text ne span (by intro h; contradiction)
    fun part le => mask_back a bp rfl part (by rwa [len] at le)
  rw [len] at reads
  have start := reads.pre (c := c) (pc := 0x11e265) (m := 2)
    (fun st d i => alloc (c := c) a.text st d i sp) rfl rfl
  refine Segment.post (m := 6) start ?_
  intro u hu
  subst u
  have b := mask_back a bp rfl (putLE 2 m) (Nat.le_of_eq len)
  obtain ⟨active, mem⟩ := mask_active a bp rfl m
  refine ⟨entered c m, ?_, rfl, rfl, ⟨active, rfl, rfl, rfl⟩, rfl, mem⟩
  intro st d i
  refine guard b.text st d i m b.sp ?_ fit
  rw [mask_copies]
  exact mask_word c.base 0x11afcc m fit

#print axioms mask

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
