import FormLang.Architecture.ServiceResidentSubmitSize
import FormLang.Architecture.ServiceResidentSubmitBodies
import FormLang.Architecture.ServiceResidentSubmitSlice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (receive Walk Poll)
open ServiceResident.Raw (Follows)
variable {st d : Status} {c : Core} {i j k cx : Nat} {bs : Bytes}

/-- After a legal length, the empty packet jumps directly to publication.
The nonempty loop advances the data and memory cursors together. -/
theorem payload {si : Nat} (t : Text (sized c bs.length si).base.m.mem)
    (bx : c.bx = 0x3fd) (data : c.r12 = 0x3f8) (lo : 0x11c103 ≤ c.di)
    (hi : c.di+bs.length ≤ 0x11d1f0) (w : Walk st i (receive bs) j true (receive bs))
    (src : Follows d (c.rx+2) (receive bs)) :
    ∃ a b e, At st d (15*bs.length+8*(j-i-bs.length)) (sized c bs.length si)
      (if bs.length = 0 then 0x11e51e else 0x11e7dd) i cx
      {c with
        base := write c.base (c.di-2) (putPacket bs), rx := c.rx+(putPacket bs).length,
        si := a, r8 := b, r11 := e} 0x11e51e j cx := by
  have pack : (putPacket bs).length = bs.length+2 := rfl
  cases bs with
  | nil =>
    obtain ⟨l,u⟩ := count w
    rw [List.length_nil] at l u
    have ij : j = i := by omega
    subst j
    rw [Nat.sub_self]
    refine ⟨si,c.r8,c.r11,?_⟩
    intro ax dx z f
    exact ⟨ax,dx,z,f,rfl⟩
  | cons b bs =>
    let v := sized c (b::bs).length si
    have ptr : v.r11 = c.di := rfl
    have size : v.r8 = (b::bs).length := rfl
    obtain ⟨r,move⟩ := bodies (c := v) (d := d) (cx := cx) t bx data (by omega)
      (by rw [ptr]; exact hi) (by rw [ptr,size]; rfl) w src
    refine ⟨r,(b::bs).length,c.di+(b::bs).length,?_⟩
    rw [pack,show c.rx+((b::bs).length+2) = c.rx+2+(b::bs).length by omega,
      putPacket, ServiceResidentPacked.write_append,
      show c.di-2+(putLE 2 (b::bs).length).length = c.di by
        change c.di-2+2 = c.di; omega]
    exact move

#print axioms payload

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
