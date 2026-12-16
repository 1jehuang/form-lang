import FormLang.Architecture.ServiceResidentMaskStages
import FormLang.Architecture.ServiceResidentMaskHigh
import FormLang.Architecture.ServiceResidentMaskWait

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {f : Supply} {x : XSt} {s t : S} {i j n : Nat}

/-- A failed high-byte poll returns with only the low byte consumed. -/
theorem Half.bad (a : Half x d s t) (poll : Traffic.Poll st t.reads (.rx (d t.rx)) j false) :
    0 < j-t.reads ∧ j-t.reads ≤ 1000000 ∧
    ∃ k u, k ≤ 8*(j-t.reads)+12 ∧ Path st d f k t u ∧ Returned x u ∧
      u.reads = j ∧ u.rx = s.rx+1 := by
  obtain ⟨pos, bound, m, k, _, cost, h⟩ :=
    high_bad (c := t.toCore) (d := d) a.text a.bx poll
  obtain ⟨v, run, core, pc, reads, cx⟩ := h.applyTo a.pc a.zero f
  have keep : v.base = t.base ∧ v.sp = t.sp ∧ v.rx = t.rx := by
    rw [core, later]
    split <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨base, sp, rx⟩ := keep
  obtain ⟨u, ret, done, count, data⟩ := returned (st := st) (d := d) (f := f)
    pc cx (base.symm ▸ a.text) (sp.trans a.sp) (x := x) (base.symm ▸ a.saved)
  exact ⟨pos, bound, k+9, u, Nat.add_le_add_right cost 9, run.join ret, done,
    count.trans reads, data.trans (rx.trans a.rx)⟩

#print axioms Half.bad

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
