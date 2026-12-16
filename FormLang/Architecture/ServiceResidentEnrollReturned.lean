import FormLang.Architecture.ServiceResidentEnrollExit
import FormLang.Architecture.ServiceResidentEnrollFlow
import FormLang.Architecture.ServiceResidentEnrollRestore

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentWipe

/-- Charge the shared four-instruction return once, certifying but not running cleanup. -/
theorem Failed.logged {ram cpu plan x p st d c pc i j ops k}
    (fail : Failed x p st d c pc i j ops k) (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) (ax cx dx : Nat) (z f : Bool) :
    ∃ n v, Trail st d n (point c pc i ax cx dx z f) v ∧ n ≤ 8*(j-i)+k+4 ∧
      v.pc = 0x1003da ∧ v.reads = j ∧ v.rx = c.rx+(Traffic.stream false ops).length ∧
      v.sent = c.sent ++ Traffic.stream true ops ∧ v.ax = 0 ∧
      ServiceResident.Callee x (machine v) ∧
      ServiceResidentBus.Certified (machine v) 0x1003da false 20523 ∧
      (∀ a, Outside a → v.base.m.mem a = p.mem a) := by
  obtain ⟨n,t,path,back,_,cap,read,out⟩ := fail.stop
  obtain ⟨a,b,e,g,h,prefixRun⟩ := path ax cx dx z f
  have returned := Trail.join prefixRun (ret_trail back.text st d j a b e g h back.sp)
  obtain ⟨callee,cert⟩ := shutdown (i := j) (cx := 0) (dx := e) (z := false) (f := h)
    boot set back (ax := 0) rfl
  exact ⟨_,_,returned,Nat.add_le_add_right cap 4,rfl,rfl,read,out,rfl,callee,cert,back.mem⟩

theorem Failed.returned {ram cpu plan x p st d c pc i j ops k}
    (fail : Failed x p st d c pc i j ops k) (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) (ax cx dx : Nat) (z f : Bool) :
    ∃ n v, run st d n (point c pc i ax cx dx z f) = some v ∧ n ≤ 8*(j-i)+k+4 ∧
      v.pc = 0x1003da ∧ v.reads = j ∧ v.rx = c.rx+(Traffic.stream false ops).length ∧
      v.sent = c.sent ++ Traffic.stream true ops ∧ v.ax = 0 ∧
      ServiceResident.Callee x (machine v) ∧
      ServiceResidentBus.Certified (machine v) 0x1003da false 20523 ∧
      (∀ a, Outside a → v.base.m.mem a = p.mem a) := by
  obtain ⟨n,v,h,b⟩ := fail.logged boot set ax cx dx z f
  exact ⟨n,v,h.run,b⟩

#print axioms Failed.logged
#print axioms Failed.returned

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll