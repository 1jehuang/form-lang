import FormLang.Architecture.ServiceResidentEnrollRow
import FormLang.Architecture.ServiceResidentEnrollStage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked

theorem Row.epoch {x p m i c} (a : Row x p m i c) (lt : i < 16) (e : Nat) :
    Segment x p c 0x11e2d4 (Traffic.receive (putLE 8 e)) 57 0x11e35f
      (fun u => Row x p m i u ∧ u.r11 = c.r10 ∧
        u.base = write c.base (0x11b800+16*i) (putLE 8 e)) := by
  let v := {c with r8 := c.r10-8}
  have av : Active x p v :=
    ⟨⟨⟨a.rbx,a.r12,a.r13,a.r14,a.r15⟩,a.sp,a.mem,a.text⟩,a.saved⟩
  have addr := a.addr
  have ne : putLE 8 e ≠ [] := by
    intro h
    have := putLE_length 8 e
    rw [h] at this
    contradiction
  have span : Field.epoch.Span v (putLE 8 e).length := by
    rw [putLE_length]
    change 0x11b800 ≤ c.r10-8 ∧ c.r10-8+8 = c.r10 ∧ c.r10 ≤ 0x11b900
    omega
  have read := av.segment (q := .epoch) (by decide) ne span (by intro h; cases h)
  rw [putLE_length] at read
  have path := read.pre (c := c) (fun st d j => address a.text st d j (by omega) (by omega)) rfl rfl
  refine path.map ?_
  rintro u ⟨active,eq⟩
  rw [epoch_copies v _ ne] at eq
  subst u
  refine ⟨⟨active,a.mask,a.id,a.addr⟩,rfl,?_⟩
  exact congrArg (fun n => write c.base n (putLE 8 e)) (show c.r10-8 = 0x11b800+16*i by omega)

#print axioms Row.epoch

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
