import FormLang.Architecture.ServiceResidentEchoSense
import FormLang.Architecture.ServiceResidentEchoCounter

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {c : Core} {st d : Status} {i r j cx n : Nat}

private def checkAt (n : Nat) := if n = 0 then Check.first else Check.retry
private def remaining (cx n : Nat) := if n = 0 then cx else 1000000-n
private def retryCost (n : Nat) := 8*n + if n = 0 then 0 else 3

/-- Only the first quiet observation initializes ECX and checks the mode;
the mode passed by both callers precludes the idle/HLT path. -/
private theorem quiets (t : Text c.base.m.mem) (nonIdle : c.si = 0)
    (le : n ≤ 1000000) (q : Traffic.Quiet st false i n) :
    PollAt st d (retryCost n) c 0x11e0dc i r cx
      (if n = 1000000 then 0x11e10b else (checkAt n).pc) (i+n) (remaining cx n) := by
  induction n with
  | zero => exact fun a e z => ⟨a,e,z,rfl⟩
  | succ n ih =>
    have a := ih (by omega) (fun k hk => q k (by omega))
    rw [ite_eq_right (by omega : n ≠ 1000000)] at a
    have b := a.join (quiet (checkAt n) t (q n (by omega)))
    have step : PollAt st d (retryCost (n+1)-2) c 0x11e0dc i r cx
        0x11e106 (i+n+1) (1000000-n) := by
      by_cases z : n = 0
      · subst n; exact b.join (mode t nonIdle)
      · have cost : retryCost (n+1)-2 = retryCost n + 6 := by
          unfold retryCost; rw [ite_eq_right (by omega : n+1 ≠ 0),ite_eq_right z]; omega
        rw [cost]
        rw [checkAt,ite_eq_right z,remaining,ite_eq_right z] at b
        exact b
    have last := step.join (decrement .sub t (by omega) (by omega))
    have sub : 1000000-n-1 = 1000000-(n+1) := by omega
    have split : 1000000-n = 1 ↔ n+1 = 1000000 := by omega
    have en : retryCost (n+1) ≥ 2 := by unfold retryCost; omega
    simp only [Nat.sub_add_cancel en,sub,split] at last
    exact last

theorem wait_sub {x : UInt8} {ok : Bool} (t : Text c.base.m.mem) (nonIdle : c.si = 0)
    (p : Traffic.Poll st i (.rx x) j ok) :
    At st d (span st i j ok) c 0x11e0dc i r c (if ok then 0x11e138 else 0x11e10b) j r := by
  apply At.of_poll
  intro cx
  cases ok <;> simp only [span, Bool.false_eq_true, ↓reduceIte]
  · rcases Nonce.failure p with ⟨eq,q,clean⟩ | ⟨n,lt,eq,q,badLine⟩
    · rw [ite_eq_left clean,eq,Nat.add_sub_cancel_left,delay,ite_eq_left (by omega)]
      exact ⟨_,quiets (cx := cx) t nonIdle (Nat.le_refl _) q⟩
    · have a := quiets (d := d) (r := r) (cx := cx) t nonIdle (Nat.le_of_lt lt) q
      rw [ite_eq_right (Nat.ne_of_lt lt)] at a
      rw [ite_eq_right badLine]
      rw [show j-1 = i+n by omega] at badLine
      have cost : 8*(j-i)-4 + delay i j = retryCost n + 4 := by
        unfold delay retryCost; split <;> split <;> omega
      rw [cost,eq]
      have b := a.join (bad (checkAt n) t badLine)
      cases n <;> exact ⟨_,b⟩
  · obtain ⟨n,lt,eq,q,ready⟩ := Nonce.success p
    have a := quiets (d := d) (r := r) (cx := cx) t nonIdle (Nat.le_of_lt lt) q
    rw [ite_eq_right (Nat.ne_of_lt lt)] at a
    have cost : 8*(j-i)-2 + delay i j = retryCost n + 6 := by
      unfold delay retryCost; split <;> split <;> omega
    rw [cost,eq]
    have b := a.join (hit (checkAt n) t ready)
    cases n <;> exact ⟨_,b⟩

#print axioms wait_sub

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
