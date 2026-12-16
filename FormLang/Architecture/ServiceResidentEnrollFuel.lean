import FormLang.Architecture.ServiceResidentEnrollRow
import FormLang.Architecture.ServiceResidentEnrollStage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked

theorem Row.fuel {x p m i c} (a : Row x p m i c) (lt : i < 16)
    (at11 : c.r11 = c.r10) (e : Nat) :
    Segment x p c 0x11e35f (Traffic.receive (putLE 8 e)) 49 0x11e30d
      (fun u => Row x p m i u ∧ u.base = write c.base (0x11b808+16*i) (putLE 8 e)) := by
  let v := {c with bp := c.r10+8}
  have active : Active x p v :=
    ⟨⟨⟨a.rbx,a.r12,a.r13,a.r14,a.r15⟩,a.sp,a.mem,a.text⟩,a.saved⟩
  have addr := a.addr
  have bound : c.r10 ≤ 0x11b8f8 := by omega
  have span : Field.fuel.Span v (putLE 8 e).length := by
    simp only [Field.Span,v,putLE_length]
    omega
  have field := active.segment (by decide : Field.fuel ≠ .mask)
    (by simp [← List.length_pos_iff,putLE_length]) span (by intro h; cases h)
  have path := field.pre (fun st d j => limit a.text st d j bound) rfl rfl
  rw [fuel_copies,putLE_length] at path
  apply Segment.map path
  rintro u ⟨h,rfl⟩
  refine ⟨⟨h,a.mask,a.id,a.addr⟩,?_⟩
  change write c.base c.r11 _ = _
  rw [at11,addr]

#print axioms Row.fuel

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
