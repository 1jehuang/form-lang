import FormLang.Architecture.ServiceResidentSubmitPayload
import FormLang.Architecture.ServiceResidentSubmitLoop
import FormLang.Architecture.ServiceResidentSubmitTag
import FormLang.Architecture.ServiceResidentSubmitCost

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (receive Walk Poll)
open ServiceResident.Raw (Follows)
variable {st d : Status} {c : Core} {i j k cx : Nat} {bs : Bytes}

/-- Consume one selected record, commit its tag, then expose the GP flag.
Only the prefix of the record occupied by this frame is overwritten. -/
theorem record {owner : Nat} (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (data : c.r12 = 0x3f8) (ptr : c.di = base owner+3) (flag : c.r10 = 0x600400+32*owner)
    (lt : owner < 16) (empty : Scrub.Low.byte c.base (base owner) = 0) (ok : bs.length ≤ 268)
    (w : Walk st i (receive (putPacket bs)) j true (receive (putPacket bs)))
    (src : Follows d c.rx (receive (putPacket bs))) :
    ∃ a b e, At st d (34+(if bs.length = 0 then 0 else 2)+15*bs.length+
      8*(j-i-(putPacket bs).length)) c 0x11e4d4 i cx
      {c with
        base := (place c.base owner bs).setM (0x600400+32*owner) 1,
        rx := c.rx+(putPacket bs).length, si := a, r8 := b, r11 := e} 0x11e529 j cx := by
  have bound : c.di = 0x11c100 + 271*owner + 3 := ptr
  have lo : 0x11c103 ≤ c.di := by omega
  have hi : c.di < 0x11d1f0 := by omega
  have addr : c.di-3 = base owner := by omega
  have addr' : c.di-2 = base owner+1 := by omega
  obtain ⟨k,si,ik,r,p,h⟩ := size (cx := cx) t bx data lo hi (by rw [addr]; exact empty) ok w src
  obtain ⟨a,b,e,m⟩ := payload (cx := cx) (c := c) (si := si) (h.text t) bx data lo (by omega) r p
  refine ⟨a,b,e,?_⟩
  let u := {c with
    base := write c.base (c.di-2) (putPacket bs), rx := c.rx+(putPacket bs).length,
    si := a, r8 := b, r11 := e}
  have uflag : u.r10 = 0x600400+32*owner := flag
  have f := publish (st := st) (d := d) (c := u) (cx := cx) (i := j) (m.text (h.text t))
    lo hi (by omega) (by omega) (by omega)
  have result := (h.join m).join f
  have kj := (count r).1
  have plen : (putPacket bs).length = bs.length+2 := rfl
  rw [show 32+(if bs.length=0 then 0 else 2)+8*(k-i-2)+(15*bs.length+8*(j-k-bs.length))+2 =
    34+(if bs.length=0 then 0 else 2)+15*bs.length+8*(j-i-(putPacket bs).length) by omega] at result
  dsimp only [u] at result
  rw [addr,addr',tag,flag] at result
  rw [flag]
  exact result

#print axioms record

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
