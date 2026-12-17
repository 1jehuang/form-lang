import FormLang.Architecture.ServiceResidentPermitScheduler

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

private theorem post15 {x w i} (g : Gate.Accepted (exec1 .ret x) w i) : w.r 15 = x.r 15 := by
  rw [g.post]
  rfl

/-- Both projected scheduler paths lead to the same first accepted CPU. -/
theorem same {ram origin f h b bs t u n st j y v z rs xs a k}
    (r : Issue.Result ram origin f h b bs t u n st j y v z rs xs a k) :
    (machine y).r 15 = v.r15 := by
  obtain ⟨_,_,_,w,_,_,_,_,_,_,_,_,_,_,eq,h₁,_,_,n₁,_,g₁,_⟩ := r.first
  obtain ⟨_,w',_,_,_,_,_,_,_,_,_,_,h₂,_,_,n₂,_,g₂,_⟩ := r.path.head eq
  have hw : w = w' := (List.cons.inj (h₁.symm.trans h₂)).1
  subst w'
  have left := (post15 g₂).trans ((n₂.preserved 15 (by decide)).trans (entered _))
  exact left.symm.trans ((post15 g₁).trans (n₁.preserved 15 (by decide)))

#print axioms same

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
