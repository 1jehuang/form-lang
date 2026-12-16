import FormLang.Architecture.ServiceResidentInterleaveMask
import FormLang.Architecture.ServiceResidentInterleaveTX
import FormLang.Architecture.ServiceResidentInterleaveAccess
import FormLang.Architecture.ServiceResidentInterleaveScrub
import FormLang.Architecture.ServiceResidentInterleaveInstall

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

private theorem end_tick {s : S} (h : endPC s.pc) (st d : Status) (f : Mask.Supply) :
    tick st d f s = none := by
  have off : ¬Site s.pc := by rcases h with p|p <;> rw [p] <;> decide
  have call : s.pc ≠ 0x1005f9 := by rcases h with p|p <;> rw [p] <;> decide
  have stop : Mask.stopped s.pc := by rcases h with p|p <;> rw [p] <;> decide
  rw [tick,ite_eq_right off,Mask.advance,ite_eq_right call,Mask.step,ite_eq_left stop]

/-- No wake is fabricated if the interrupt action fails. A separate
proof handles register and stack effects of the actual handler. -/
theorem action {s : S} (permit : endPC s.pc ∨ Covered s) (st d : Status)
    (f : Mask.Supply) (m : Bytes)
    (wake : Mask.Parked s → Mask.wakeAt f (overlay m s) = (Mask.wakeAt f s).map (overlay m)) :
    tick st d f (overlay m s) = (tick st d f s).map (overlay m) := by
  rcases permit with done | a | a | a
  · rw [end_tick done,end_tick (s := overlay m s) done]; rfl
  · have lo := a.lo
    have hi := a.hi
    have no : ¬Site s.pc := by unfold Site; omega
    simp only [tick,show (overlay m s).pc = s.pc from rfl,ite_eq_right no,Mask.advance,
      ite_eq_right (show s.pc ≠ 0x1005f9 by omega),mask_step a]
  · simp only [tick,show (overlay m s).pc = s.pc from rfl,ite_eq_left a.code,send_step a]
  · have no : ¬Site s.pc := by rw [a.pc]; decide
    simp only [tick,show (overlay m s).pc = s.pc from rfl,ite_eq_right no,Mask.advance,
      ite_eq_left a.pc,wake a]

theorem clearing {s : S} {ie u} (a : Clearing (machine s) ie u) (m : Bytes) :
    let p := ServicePilotLiveDecode.bytes (machine (overlay m s))
    let q := ServicePilotLiveDecode.bytes (machine s)
    Scrub.step (Scrub.ram p) (Scrub.live p) u = Scrub.step (Scrub.ram q) (Scrub.live q) u :=
  a.step (Nonce.Shared.stable_image m s.base.m.mem)

#print axioms action
#print axioms clearing

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
