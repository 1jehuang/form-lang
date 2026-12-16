import FormLang.Architecture.ServiceResidentFrontEnd
import FormLang.Architecture.ServiceResidentFrontPoll
import FormLang.Architecture.ServiceResidentFrontMove
import FormLang.Architecture.ServiceResidentFrontView
import FormLang.Architecture.ServiceResidentFrontHandoff
import FormLang.Architecture.ServiceResidentFrontStartup

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentWipe ServiceResident.Raw
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)

variable {x : XSt} {d st : Status} {s t : S} {ram cpu plan ie p}

theorem Tracked.advance (p : Tracked x d s) (h : Text x.m.mem)
    (r : step st d s = some t) : Tracked x d t := by
  cases p.site with
  | address pc rx =>
    rw [taken r pc (at_11e21d (p.text h))]
    refine p.same rfl (by omega) (by omega) (by simp [act,pc]) rfl rfl
      (.poll (.limit (by simp [act,pc])) (by change s.rx < 8; omega) (by simp [act,rx]))
  | poll pos room addr => exact poll_step h p pos room addr r
  | data pos => exact data_step h p pos r
  | last pos => exact end_step h p pos r

/-- The greeting cannot hand off early. Its actual live prefix either starts
RX or supplies the mapped RET state, without a prediction of future samples. -/
theorem after_tx {n u} (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (ran : Hello.run p.mem st n (Hello.start p) = some u) :
    Reached x ie st d (enter x (Hello.hand x ie p u)) := by
  have endAt := tx_handoff boot set ran
  unfold Hello.hand
  split
  · next pc =>
    change Reached _ _ _ _ (.prior (.scrub _ _ _))
    rw [pc]
    exact .scrub set (Wiping.beginAt _ (endAt.2 pc).toMapped)
  · rw [enter]
    split
    · next pc =>
      refine .intake set ⟨Nat.zero_le _, ?_, fun _ => (endAt.1 pc).1, .address pc rfl⟩
      change _ = ServiceResidentPacked.write _ _ (window d 0 (if u.pc = 0x11e24f then 0-1 else 0))
      rw [ite_eq_right (by omega)]
      rfl
    · exact .serial set ran

theorem after_setup {n} (boot : Startup.Run ram cpu plan x)
    (ran : Prime.run n (Prime.start x) = some p) :
    Reached x ie st d (enter x (Hello.enter p)) := by
  unfold Hello.enter
  split
  · next pc =>
    rw [enter, ite_eq_right (show (Hello.start p).pc ≠ 0x11e21d by change p.pc ≠ _; omega)]
    exact .serial ((setup_at boot ran).2.2 pc) (n := 0) rfl
  · exact .setup ran

#print axioms Tracked.advance
#print axioms after_tx
#print axioms after_setup
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
