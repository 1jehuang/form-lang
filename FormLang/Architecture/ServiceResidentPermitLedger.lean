import FormLang.Architecture.ServiceResidentPermitScheduler
import FormLang.Architecture.ServiceResidentPermitService
import FormLang.Architecture.ServiceResidentPermitPacket
import FormLang.Architecture.ServiceResidentPermitMemory

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
theorem settled {ram f nonce n s t fs x e y w b j}
    (p : Issue.Settled ram f nonce n s t fs x e y w b j) : b.r 15 = x.r 15 :=
  (service p.service).trans (issue p.issue)

theorem source {ram f nonce x e v bank fs}
    (p : Transmit.Source ram f nonce x e v bank fs) : v.r 15 = x.r 15 := by
  obtain ⟨_,_,_,_,_,_,_,_,entry,_,_,_,pub,_⟩ := p.path
  exact (publish pub).trans (settled entry)

/-- Permission belongs to the enrolled session, not to the current job.
Record the register at each position even when the same owner reappears. -/
def Has (enabled : Nat) (x : XSt) (_ : Entry) := x.r 15 = enabled

variable {enabled : Nat}

private theorem sweep {ram f nonce last x cs es z xs ops a k}
    (p : Issue.Sweep ram f nonce last x cs es z xs ops a k) (live : x.r 15 = enabled) :
    Packet.Each (Has enabled) es xs ∧ z.r 15 = enabled := by
  induction p with
  | idle _ miss => exact ⟨.nil,(returned miss.call).trans live⟩
  | hit _ pick _ _ _ paid _ ih =>
    have eq := (picked pick).trans live
    obtain ⟨tail,endAt⟩ := ih ((complete _ _).trans ((settled paid).trans eq))
    exact ⟨.cons eq tail,endAt⟩

private theorem rest {ram f h origin s x bs rs es z xs ops a k}
    (p : Issue.Trace ram f h origin s x bs rs es z xs ops a k) (live : x.r 15 = enabled) :
    Packet.Each (Has enabled) es xs ∧ z.r 15 = enabled := by
  induction p with
  | stop => exact ⟨.nil,live⟩
  | turn t _ ih =>
    obtain ⟨front,h⟩ := sweep t.path.steps ((intake _ _).trans live)
    obtain ⟨back,endAt⟩ := ih h
    exact ⟨front.append back,endAt⟩

theorem ordered {ram f h origin x b bs es u z rs xs a k}
    (p : Issue.Completion ram f h origin x b bs es u z rs xs a k) (live : x.r 15 = enabled) :
    Packet.Each (Has enabled) es xs ∧ z.r 15 = enabled := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,_,_,first,tail⟩ := p.path
  obtain ⟨front,h⟩ := sweep first.steps live
  obtain ⟨back,endAt⟩ := rest tail.steps h
  exact ⟨front.append back,endAt⟩

#print axioms settled
#print axioms source
#print axioms Has
#print axioms ordered

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
