import FormLang.Architecture.ServiceResidentSubmitWait

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

/-- A failed receive reaches the refusal site without advancing the data cursor. -/
theorem refuse {st d : Status} {c : Core} {i j cx : Nat} {v : UInt8}
    (a : Field) (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (si : c.si = 1000000)
    (p : Traffic.Poll st i (.rx v) j false) :
    i < j ∧ j-i ≤ 1000000 ∧ ∃ k, k ≤ 8*(j-i) ∧
      At st d k c a.poll i cx
        {c with si := if st (j-1) &&& 0x1e = 0 then 0 else 1000000-(j-i-1)} 0x11e450 j cx ∧
      k = if st (j-1) &&& 0x1e = 0 then 8*(j-i) else 8*(j-i-1)+5 := by
  rcases Nonce.failure p with ⟨rfl, q, clear⟩ | ⟨n, lt, rfl, q, fault⟩
  · refine ⟨by omega, by omega, 8*1000000, by omega, ?_⟩
    rw [ite_eq_left clear, ite_eq_left clear, Nat.add_sub_cancel_left]
    exact ⟨delay a t bx si (Nat.le_refl _) q, rfl⟩
  · refine ⟨by omega, by omega, 8*n+5, by omega, ?_⟩
    rw [ite_eq_right fault, ite_eq_right fault, show i+n+1-i-1 = n by omega]
    rw [Nat.add_sub_cancel] at fault
    have w := delay (cx := cx) (d := d) a t bx si (Nat.le_of_lt lt) q
    rw [ite_eq_right (Nat.ne_of_lt lt)] at w
    exact ⟨w.join (bad (c := {c with si := 1000000-n}) a t bx fault), rfl⟩

#print axioms refuse

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
