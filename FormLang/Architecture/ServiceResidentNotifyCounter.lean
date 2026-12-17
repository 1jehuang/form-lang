import FormLang.Architecture.ServiceResidentNotifySites
import FormLang.Architecture.ServiceResidentNotifyRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

variable {st : Status} {c : Core} {i cx : Nat}

private theorem branch (w : Field) (t : Ready c) (ax dx : Nat) (z f : Bool) :
    Trail st 1 (point c (w.afterTest+3) i ax cx dx z f)
      (point c (if z then 0x11e450 else w.poll) i ax cx dx z f) := by
  cases w with
  | banner =>
    refine logStep (at_11eb3f t.code) rfl (by decide) rfl trivial ?_
    rw [show 0x11e450 = Enroll.jump (Field.banner.afterTest+3+6) true 1781 by decide]
    cases z <;> rfl
  | count =>
    refine logStep (at_11ebdf t.code) rfl (by decide) rfl trivial ?_
    rw [show 0x11e450 = Enroll.jump (Field.count.afterTest+3+6) true 1941 by decide]
    cases z <;> rfl

theorem dec (w : Field) (t : Ready c) {n : Nat} (lt : n < 1000000) :
    At st 2 (attempted c n) w.afterTest i cx (attempted c (n+1))
      (if n+1 = 1000000 then 0x11e450 else w.poll) i cx := by
  have site : fetch c.base.m.mem w.afterTest = some (.common .dec, 3) := by
    cases w with
    | banner => exact at_11eb3c t.code
    | count => exact at_11ebdc t.code
  have v : (1000000-n+2^32-1)%2^32 = 1000000-(n+1) := by omega
  have flag : (1000000-(n+1) == 0) = true ↔ n+1 = 1000000 := by
    rw [beq_iff_eq]; omega
  intro ax dx z f
  refine ⟨ax,dx,1000000-(n+1) == 0,f,logStep site rfl (by cases w <;> decide) rfl trivial ?_⟩
  change Trail st 1 (point {c with di := (1000000-n+2^32-1)%2^32}
    (w.afterTest+3) i ax cx dx ((1000000-n+2^32-1)%2^32 == 0) f) _
  simp only [v, ← flag]
  exact branch (c := attempted c (n+1)) w ⟨t.code,t.bx,t.tx⟩ ax dx _ f

#print axioms dec

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
