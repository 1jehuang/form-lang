import FormLang.Architecture.ServiceResidentSubmitRefuse
import FormLang.Architecture.ServiceResidentSubmitBodies
import FormLang.Architecture.ServiceResidentSubmitSlice
import FormLang.Architecture.ServiceResidentSubmitOpening


/-! Failed payload reception in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResident.Raw (Follows Oversize)
open Traffic (receive Walk Poll)

/-- Only the successful proper prefix is stored before the next poll fails. -/
theorem unfinished {st d : Status} {c : Core} {i k j cx : Nat} {xs : Bytes} {v : UInt8}
    (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (data : c.r12 = 0x3f8)
    (lo : 0x11c100 ≤ c.r11) (hi : c.r11+xs.length ≤ 0x11d1f0)
    (endp : c.r11+xs.length < c.di+c.r8) (fit : c.di+c.r8 < 2^64)
    (w : Walk st i (receive xs) k true (receive xs)) (src : Follows d c.rx (receive xs))
    (p : Poll st k (.rx v) j false) :
    ∃ u z, z ≤ 15*xs.length+8*(j-i)+2 ∧ At st d z c 0x11e7dd i cx u 0x11e450 j cx ∧
      u.base = write c.base c.r11 xs ∧ u.rx = c.rx+xs.length ∧ u.sp = c.sp := by
  induction xs generalizing i c with
  | nil =>
    cases w
    obtain ⟨_, _, z, bound, run, _⟩ := refuse (c := {c with si := 1000000})
      (d := d) (cx := cx) .payload t bx rfl p
    refine ⟨_, _, ?_, (setup t).join run, rfl, rfl, rfl⟩
    simp only [List.length_nil]
    omega
  | cons v xs ih =>
    obtain ⟨m, lt, poll, byte, tail, rest⟩ := uncons w src
    simp only [List.length_cons] at hi endp ⊢
    have top : c.r11 < 0x11d1f0 := by omega
    have start := setup (st := st) (d := d) (i := i) (cx := cx) t
    have ready := (wait (c := {c with si := 1000000}) (d := d) (cx := cx)
      .payload t bx rfl poll).2.2
    have step := body (c := {c with si := 1000000-(m-i-1)}) (st := st) (d := d)
      (i := m) (cx := cx) t data lo top fit
    have prefixRun := (start.join ready).join step
    dsimp only at prefixRun
    rw [byte, ite_eq_right (show c.r11+1 ≠ c.di+c.r8 by omega)] at prefixRun
    let next := {c with base := store c.base c.r11 v, rx := c.rx+1, r11 := c.r11+1, si := 1000000-(m-i-1)}
    obtain ⟨u, z, bound, run, mem, rx, sp⟩ := ih (c := next) (t.byte lo top v) bx data
      (by change 0x11c100 ≤ c.r11+1; omega) (by dsimp [next]; omega)
      (by dsimp [next]; omega) fit tail rest
    refine ⟨u, _, ?_, prefixRun.join run, mem, ?_, sp⟩
    · have ticks := (count tail).1
      have failed := (refuse (c := {c with si := 1000000}) (d := d) (cx := cx)
        .payload t bx rfl p).1
      omega
    · dsimp [next] at rx
      omega

#print axioms unfinished
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
