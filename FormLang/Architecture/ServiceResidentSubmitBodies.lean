import FormLang.Architecture.ServiceResidentSubmitWait
import FormLang.Architecture.ServiceResidentSubmitByte
import FormLang.Architecture.ServiceResidentSubmitBody

/-! Exact payload traversal in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResident.Raw (Follows)
open Traffic (receive Walk Poll)

variable {st d : Status} {i j r : Nat}

private theorem payloadTicks {xs : Bytes}
    (w : Walk st i (receive xs) j true (receive xs)) (src : Follows d r (receive xs)) :
    i + xs.length ≤ j := by
  induction xs generalizing i r with
  | nil => cases w; exact Nat.le_refl _
  | cons v xs ih =>
    obtain ⟨k, lt, _, _, tail, rest⟩ := uncons w src
    have := ih tail rest
    simp only [List.length_cons]
    omega

theorem bodies {c : Core} {xs : Bytes} {cx : Nat} (t : Text c.base.m.mem)
    (bx : c.bx = 0x3fd) (data : c.r12 = 0x3f8) (lo : 0x11c100 ≤ c.r11)
    (hi : c.r11+xs.length ≤ 0x11d1f0) (endp : c.r11+xs.length = c.di+c.r8)
    (w : Walk st i (receive xs) j true (receive xs)) (src : Follows d c.rx (receive xs)) :
    ∃ si, At st d (15*xs.length+8*(j-i-xs.length)) c
      (if xs.length=0 then 0x11e51e else 0x11e7dd) i cx
      {c with base:=write c.base c.r11 xs, rx:=c.rx+xs.length, r11:=c.r11+xs.length, si:=si}
      0x11e51e j cx := by
  induction xs generalizing i c with
  | nil =>
    cases w
    rw [Nat.sub_self]
    exact ⟨c.si, fun ax dx z f => ⟨ax,dx,z,f,rfl⟩⟩
  | cons v xs ih =>
    obtain ⟨k, lt, poll, byte, tail, rest⟩ := uncons w src
    simp only [List.length_cons] at hi endp ⊢
    have bound := payloadTicks tail rest
    have top : c.r11 < 0x11d1f0 := by omega
    have start := setup (st := st) (d := d) (i := i) (cx := cx) t
    have ready := (wait (c := {c with si := 1000000}) (d := d) (cx := cx)
      .payload t bx rfl poll).2.2
    have step := body (c := {c with si := 1000000-(k-i-1)}) (st := st) (d := d)
      (i := k) (cx := cx) t data lo top (by dsimp; omega)
    have prefixRun := (start.join ready).join step
    dsimp only at prefixRun
    simp only [byte, show (c.r11+1 = c.di+c.r8) = (xs.length = 0) by apply propext; omega] at prefixRun
    let next := {c with base := store c.base c.r11 v, rx := c.rx+1, r11 := c.r11+1, si := 1000000-(k-i-1)}
    obtain ⟨si, run⟩ := ih (c := next) (t.byte lo top v) bx data
      (by change 0x11c100 ≤ c.r11+1; omega) (by dsimp [next]; omega)
      (by dsimp [next]; omega) tail rest
    refine ⟨si, ?_⟩
    rw [show 15*(xs.length+1)+8*(j-i-(xs.length+1)) =
      2+(8*(k-i-1)+6)+7+(15*xs.length+8*(j-k-xs.length)) by omega,
      show c.rx+(xs.length+1) = c.rx+1+xs.length by omega,
      show c.r11+(xs.length+1) = c.r11+1+xs.length by omega]
    exact prefixRun.join run

#print axioms bodies
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
