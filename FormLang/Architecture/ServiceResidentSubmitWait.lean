import FormLang.Architecture.ServiceResidentSubmitPoll
import FormLang.Architecture.ServiceResidentSubmitCounter
import FormLang.Architecture.ServiceResidentNoncePoll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Quiet Poll)
variable {st d : Status} {c : Core} {i cx j n : Nat}

theorem delay (a : Field) (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (si : c.si = 1000000)
    (le : n ≤ 1000000) (q : Quiet st false i n) :
    At st d (8*n) c a.poll i cx {c with si := 1000000-n}
      (if n = 1000000 then 0x11e450 else a.poll) (i+n) cx := by
  induction n with
  | zero =>
    rw [Nat.sub_zero, show ({c with si := 1000000} : Core) = c from by rw [← si]]
    intro ax dx z f
    exact ⟨ax,dx,z,f,rfl⟩
  | succ n ih =>
    let u := {c with si := 1000000-n}
    have p := ih (by omega) (fun k lt => q k (by omega))
    rw [ite_eq_right (show n ≠ 1000000 by omega)] at p
    obtain ⟨z,m⟩ := q n (by omega)
    have h : u.si = 1000000-n := rfl
    have a₁ := quiet (c := u) (d := d) (cx := cx) a t bx z m
    have a₂ := counter (c := u) (st := st) (d := d) (i := i+n+1) (cx := cx) a t
      (by omega) (by omega)
    have next := (p.join a₁).join a₂
    rw [show 8*n+6+2 = 8*(n+1) by omega,
      show (if u.si = 1 then 0x11e450 else a.poll) =
        (if n+1 = 1000000 then 0x11e450 else a.poll) by split <;> split <;> omega,
      show u.si-1 = 1000000-(n+1) by omega] at next
    exact next

theorem wait (a : Field) (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (si : c.si = 1000000)
    {v : UInt8} (p : Poll st i (.rx v) j true) :
    i < j ∧ j-i ≤ 1000000 ∧ At st d (8*(j-i-1)+6) c a.poll i cx
      {c with si := 1000000-(j-i-1)} a.get j cx := by
  obtain ⟨n,lt,rfl,q,r⟩ := Nonce.success p
  refine ⟨by omega, by omega, ?_⟩
  rw [show i+n+1-i-1 = n by omega]
  have w := delay (cx := cx) (d := d) a t bx si (Nat.le_of_lt lt) q
  rw [ite_eq_right (Nat.ne_of_lt lt)] at w
  exact w.join (hit (c := {c with si := 1000000-n}) a t bx r)

#print axioms delay
#print axioms wait

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
