import FormLang.Architecture.ServiceResidentNotifySlice
import FormLang.Architecture.ServiceResidentNotifyTail

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
variable {origin y : XSt} {count : Nat} {st d : Status} {i r j k : Nat} {out : List UInt8}
  {ok : Bool} {ops : List Traffic.Op} {t : S} {ph : Phase}

private theorem during (p : Outcome origin y count st i r out j ok ops t)
    (ie : Bool) {q} (le : q ≤ bill st i j ok ops.length) (left : Nat) :
    ∃ ph s, Slice origin y count ie st i r out q left ph s := by
  obtain ⟨_,h,_⟩ := p.path.cut q le
  exact ⟨_,_,p.slice h.run ie left⟩

/-- Switch to the epilogue only after the *actual* poll bill. In
particular a refusal cannot consume a single extra status sample. -/
theorem Finish.reached (p : Finish origin y count st d i r out k ph) (ie : Bool)
    {q : Nat} (le : q ≤ k) : ∃ b s, Slice origin y count ie st i r out q (k-q) b s := by
  cases p with
  | sent h => exact during h ie le _
  | @refused j ops t v h a =>
    by_cases early : q ≤ bill st i j false ops.length
    · exact during h ie early _
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
    obtain ⟨b,s,seen,reads,rx,sent,mem,wipe,replay⟩ := a.cut ie (Nat.le_of_add_le_add_left le)
    rw [Nat.add_sub_add_left]
    have pre := h.slice h.path.run ie 20532
    refine ⟨b,s,seen,?_,rx.trans h.rx,?_,mem.trans ?_,wipe,?_⟩
    · rw [reads]; exact pre.status
    · rw [sent]; exact pre.sent
    · rw [h.base]
    · intro u w irq hs
      rw [reads] at hs
      exact append (pre.replay u w irq hs) (replay u w irq)

#print axioms Finish.reached

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
