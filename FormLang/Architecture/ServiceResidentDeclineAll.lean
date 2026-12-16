import FormLang.Architecture.ServiceResidentDeclineLocate
import FormLang.Architecture.ServiceResidentDeclineStub
import FormLang.Architecture.ServiceResidentDeclineDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
variable {h : Header} {st d : Status} {i r j : Nat} {m : Nat}

/-- Locate a failed sample among ordinary packets. The row witness is
used only to establish the strict prefix shape, not to execute a suffix. -/
private theorem failed_rows {b : Batch} (ok : b.Valid h h.start) (eq : b.mask = m)
    {pre tail : Bytes} {v : UInt8} {k : Nat}
    (atByte : packets b.packets = pre ++ v::tail)
    (w : Walk st i (receive pre) k true (receive pre))
    (poll : Poll st k (.rx v) j false) (src : Follows d r (receive pre)) :
    Refusing h m st d i r := by
  obtain ⟨ps,lane,bs,ts,xs,ys,rows,rfl,row⟩ := locate atByte
  obtain ⟨l,_,_,front,_,last,_⟩ := parts w src
  have len := ok.sizes (lane,bs) (by rw [rows]; simp)
  refine ⟨j,ps,lane,xs,⟨bs,ts,?_⟩,⟨l,front,.poll (short len row) last poll⟩,src⟩
  rw [← eq,← rows]
  exact ok

/-- Every accepted nonzero mask determines either a complete batch on
the actual input tapes, or a failed row with no further tape obligations.
An I/O failure takes precedence over any wider unobserved length. -/
theorem classify (h : Header) (m : Nat) (nz : m ≠ 0) (fit : m < 2^16)
    (sub : m &&& h.enabled = m) (st d : Status) (i r : Nat) :
    (∃ j b, ReadyRows h m st d i r j b) ∨ Refusing h m st d i r := by
  rcases parse nz fit sub d r with ⟨b,ok,eq,src⟩ | ⟨ps,lane,len,long,src⟩
  · rcases offered_field st i src with ⟨j,w⟩ | ⟨_,_,_,_,_,whereAt,w,p,incoming⟩
    · exact .inl ⟨j,b,ok,eq,w,src⟩
    · exact .inr (failed_rows ok eq whereAt w p incoming)
  right
  obtain ⟨bs,tail,valid⟩ := shape long
  obtain ⟨left,right⟩ := field_split src
  rcases offered_field st i left with ⟨k,w⟩ | ⟨_,_,pre,v,rest,eq,w,p,incoming⟩
  · rcases offered_field st k right with ⟨j,last⟩ | ⟨j,l,xs,v,rest,eq,last,stop,live⟩
    · exact ⟨j,ps,lane,_,⟨bs,tail,valid⟩,⟨k,w,.wide long.large long.width last⟩,src⟩
    · have lenEq := congrArg List.length eq
      rw [putLE_length,List.length_append,List.length_cons] at lenEq
      exact ⟨j,ps,lane,xs,⟨bs,tail,valid⟩,⟨k,w,.poll (.inl (by omega)) last stop⟩,
        field_join left live⟩
  · apply failed_rows valid rfl (tail := rest ++ packets ((lane,bs)::tail)) _ w p incoming
    change packets (ps ++ (lane,bs)::tail) = _
    rw [packets,List.flatMap_append,← packets,eq,List.append_assoc]
    rfl

#print axioms classify

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
