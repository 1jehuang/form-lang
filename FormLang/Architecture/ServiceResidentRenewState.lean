import FormLang.Architecture.ServiceResidentRenewDecision

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem Decision.result {x count st d f s n t} (p : Decision x count st d f s n t) :
    (t.pc = 0x11e4c0 → Mask.Selected d s t ∧ Mask.pair d s ≠ 0 ∧ t.sent = s.sent) ∧
    (t.pc = 0x1003da → ∃ ok, Done.End x st d f s n t ok ∧
      (ok = true → t.sent = s.sent ++ Sys.KResident.done count ∧ Mask.pair d s = 0 ∧
        t.rx = s.rx+2)) := by
  cases p with
  | refused _ _ r =>
    exact ⟨fun h => absurd (r.pc.symm.trans h) (by decide), fun _ => ⟨false,r,by simp⟩⟩
  | search b nz pc =>
    exact ⟨fun _ => ⟨b.branch,nz,b.mask.path.effect.2.2.1⟩,
      fun h => absurd (pc.symm.trans h) (by decide)⟩
  | stop _ _ r _ =>
    refine ⟨fun h => absurd (r.pc.symm.trans h) (by decide), fun _ =>
      ⟨_,r.toEnd,fun ok => ⟨?_,r.zeroMask,r.rx⟩⟩⟩
    rw [r.sent,r.complete ok]
    simp [Traffic.send,List.map_map,Function.comp_def,Traffic.Op.byte]

theorem Decision.output {x count st d f s n t} (p : Decision x count st d f s n t) :
    ∃ k, k ≤ 12 ∧ t.sent = s.sent ++ (Sys.KResident.done count).take k := by
  cases p with
  | refused reason _ _ => exact ⟨0,by decide,by simp [reason.2.path.effect.2.2.1]⟩
  | search b _ _ => exact ⟨0,by decide,by simp [b.mask.path.effect.2.2.1]⟩
  | @stop _ _ _ _ ops _ _ w r _ =>
    have sent := (Transmit.sent w).1
    have size := congrArg List.length sent
    simp only [Traffic.send,List.length_map,List.length_take,Sys.KResident.Stream.done_length] at size
    refine ⟨ops.length,by omega,?_⟩
    rw [r.sent]
    conv => lhs; rw [sent]
    simp [Traffic.send,List.map_map,Function.comp_def,Traffic.Op.byte]

#print axioms Decision.result
#print axioms Decision.output

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
