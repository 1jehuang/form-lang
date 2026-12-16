import FormLang.Architecture.ServiceResidentDeclineFault
import FormLang.Architecture.ServiceResidentDeclineParse

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
variable {h : Header} {st d : Status} {i r j : Nat} {m : Nat}

/-- Successful or truncated evidence for the next field, leaving the rest
of the tape completely free. -/
theorem offered_field {xs : Bytes} (st : Status) (i : Nat) (src : Follows d r (receive xs)) :
    (∃ j, Walk st i (receive xs) j true (receive xs)) ∨
    ∃ j k pre v tail, xs = pre ++ v::tail ∧ Walk st i (receive pre) k true (receive pre) ∧
      Poll st k (.rx v) j false ∧ Follows d r (receive pre) := by
  rcases attempt st i xs with ok | ⟨j,pre,_,_,_,fail⟩
  · exact .inl ok
  obtain ⟨k,v,tail,eq,done,stop⟩ := «partial» fail
  exact .inr ⟨j,k,pre,v,tail,eq,done,stop,src.walk fail⟩

/-- Only a framing claim, not authorization to run a well-formed packet. -/
def ReadyRows (h : Header) (m : Nat) (st d : Status) (i r j : Nat) (b : Batch) : Prop :=
  b.Valid h h.start ∧ b.mask = m ∧ Walk st i (receive (packets b.packets)) j true
    (receive (packets b.packets)) ∧ Follows d r (receive (packets b.packets))

def Refusing (h : Header) (m : Nat) (st d : Status) (i r : Nat) :=
  ∃ j ps lane xs, Fault h m st d i r j ps lane xs

theorem field_split {xs ys : Bytes} (src : Follows d r (receive (xs++ys))) :
    Follows d r (receive xs) ∧ Follows d (r+xs.length) (receive ys) := by
  rw [Traffic.receive, List.map_append] at src
  have cut := Enroll.split_input src
  simpa only [Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte] using
    (show Follows d r (receive xs) ∧
      Follows d (r+(Traffic.stream false (receive xs)).length) (receive ys) from cut)

theorem field_join {xs ys : Bytes} (p : Follows d r (receive xs))
    (q : Follows d (r+xs.length) (receive ys)) : Follows d r (receive (xs++ys)) := by
  rw [Traffic.receive,List.map_append]
  apply p.append
  rw [Traffic.receive_stream]
  exact q

#print axioms offered_field
#print axioms field_split
#print axioms field_join

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
