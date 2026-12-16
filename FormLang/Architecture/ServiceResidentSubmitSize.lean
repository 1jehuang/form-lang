import FormLang.Architecture.ServiceResidentSubmitByte
import FormLang.Architecture.ServiceResidentSubmitWait
import FormLang.Architecture.ServiceResidentSubmitStart
import FormLang.Architecture.ServiceResidentSubmitLow
import FormLang.Architecture.ServiceResidentSubmitLen
import FormLang.Architecture.ServiceResidentSubmitFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (receive Walk Poll)
open ServiceResident.Raw (Follows)
variable {st d : Status} {c : Core} {i j k cx : Nat} {bs : Bytes}

theorem At.text {x y p q n} {u : Core} (r : At st d n c p i x u q j y)
    (t : Text c.base.m.mem) : Text u.base.m.mem := by
  obtain ⟨_,_,_,_,h⟩ := r 0 0 false false
  exact t.move fun a lo hi => h.keep a (by unfold Away; omega)

def sized (c : Core) (n si : Nat) : Core :=
  let v := {c with base := write c.base (c.di-2) (putLE 2 n), rx := c.rx+2, si := si}
  if n = 0 then v else {v with r8 := n, r11 := c.di}

/-- The two length bytes are sampled separately. The high-byte guard reads
back the low byte from the actual post-store state. -/
theorem size (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (data : c.r12 = 0x3f8)
    (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0)
    (empty : Scrub.Low.byte c.base (c.di-3) = 0) (ok : bs.length ≤ 268)
    (w : Walk st i (receive (putPacket bs)) j true (receive (putPacket bs)))
    (src : Follows d c.rx (receive (putPacket bs))) :
    ∃ l si, i+2 ≤ l ∧ Walk st l (receive bs) j true (receive bs) ∧ Follows d (c.rx+2) (receive bs) ∧
      At st d (32+(if bs.length = 0 then 0 else 2)+8*(l-i-2)) c 0x11e4d4 i cx
        (sized c bs.length si) (if bs.length = 0 then 0x11e51e else 0x11e7dd) l cx := by
  obtain ⟨m,l,im,ml,p,q,a,b,tail,src'⟩ := lengths w src
  refine ⟨l,1000000-(l-m-1),by omega,tail,src',?_⟩
  let u := {c with si := 1000000-(m-i-1)}
  let v := {c with base := store c.base (c.di-2) (d c.rx), rx := c.rx+1, si := 1000000}
  have z := vacant (st := st) (d := d) (i := i) (cx := cx) t lo hi empty
  have p₁ := (wait (c := {c with si := 1000000}) (d := d) (cx := cx) .low t bx rfl p).2.2
  have p₂ := low (st := st) (d := d) (i := m) (cx := cx) (c := u) t data lo hi
  have tv : Text v.base.m.mem := p₂.text t
  have p₃ := (wait (c := v) (d := d) (cx := cx) .high tv bx rfl q).2.2
  have p₄ := length (st := st) (i := l) (cx := cx) t data lo hi ok a b (1000000-(l-m-1))
  have h := (((z.join p₁).join p₂).join p₃).join p₄
  rw [show 32+(if bs.length = 0 then 0 else 2)+8*(l-i-2) =
    4+(8*(m-i-1)+6)+5+(8*(l-m-1)+6)+(11+if bs.length=0 then 0 else 2) by omega]
  exact h

#print axioms At.text
#print axioms size

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
