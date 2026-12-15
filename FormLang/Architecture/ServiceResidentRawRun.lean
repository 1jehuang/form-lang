import FormLang.Architecture.ServiceResidentRawStep
import FormLang.Architecture.ServiceResidentRawBudget

/-! Finite observations from a single controller. The horizon counts attempts
after READY. Exhausting it is a clean boundary, not DONE. Data is indexed
only by transferred RX bytes, status by all completed line-status reads. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

open ResidentPoll (Cursor Complete)

inductive Tag where
  | online | waiting | rejected | stopped
  deriving DecidableEq

inductive Result (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (status : Status) (limit : Nat) : Nat → List Op → Tag → Prop where
  | opening {j xs : _} (bad : Head x status j xs) : Result ram x f status limit j xs .rejected
  | online {h bs es s y k i front : _} (endAt : bs.length = limit)
      (c : Cursor ram x f h status bs es s y k i front) (eq : Boundary h bs s front) :
      Result ram x f status limit i front .online
  | waiting {h bs es s y k i front : _} (more : bs.length < limit)
      (c : Cursor ram x f h status bs es s y k i front) (eq : Boundary h bs s front)
      (idle : ∀ n, Traffic.Quiet status false i n) : Result ram x f status limit i front .waiting
  | failed {h bs es s y k i front j xs : _} (more : bs.length < limit)
      (c : Cursor ram x f h status bs es s y k i front) (eq : Boundary h bs s front)
      (loss : Lost ram x f h es s y k status i j xs) :
      Result ram x f status limit j (front ++ xs) .rejected
  | stopped {h bs j : _} (more : bs.length < limit) (done : Complete ram x f h bs status j) :
      Result ram x f status limit j (Traffic.schedule h bs) .stopped

/-- The unobserved suffix of the RX stream is not part of the certificate. -/
structure Receipt (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (status : Status) (d : Nat → UInt8) (limit j : Nat) (xs : List Op) (tag : Tag) : Prop where
  input : Follows d 0 xs
  result : Result ram x f status limit j xs tag

variable {limit : Nat} {tag : Tag}

theorem Receipt.unread (r : Receipt ram x f status d limit j xs tag) {t : Nat → UInt8}
    (agree : ∀ k, k < (Traffic.stream false xs).length → t k = d k) :
    Receipt ram x f status t limit j xs tag :=
  ⟨r.input.same (by simpa only [Nat.zero_add] using agree),r.result⟩

private theorem advances {status i ops cap j pass xs}
    (m : ResidentPoll.Meter status i ops cap j pass xs) : i ≤ j := by
  obtain ⟨_, _, _, eq, _⟩ := Abort.cost m.run
  omega

theorem extendPrefix {ram x f h status d limit} {bs es s y k i front}
    (c : ResidentPoll.Cursor ram x f h status bs es s y k i front) (eq : Boundary h bs s front)
    (rx : Follows d 0 front) (left : Nat) (count : bs.length + left = limit)
    (fits : s.count + 16*left < 2^64) :
    ∃ j ys tag, Receipt ram x f status d limit j (front ++ ys) tag ∧ i ≤ j := by
  induction left generalizing bs es s y k i front with
  | zero =>
    refine ⟨i, [], .online, ?_, Nat.le_refl i⟩
    rw [List.append_nil]
    exact ⟨rx, .online count c eq⟩
  | succ n ih =>
    obtain ⟨_, _, _, p, _⟩ := c.online
    have more : bs.length < limit := by omega
    rcases step p status d i (0 + (Traffic.stream false front).length) (by omega) with
      idle | ⟨j,xs,read,bad⟩ | ⟨j,read,m⟩ | ⟨b,j,ok,read,m⟩
    · refine ⟨i, [], .waiting, ?_, Nat.le_refl i⟩
      rw [List.append_nil]
      exact ⟨rx, .waiting more c eq idle⟩
    · refine ⟨j, xs, _, ⟨rx.append read, .failed more c eq bad⟩, ?_⟩
      obtain ⟨_, _, _, _, m, _⟩ := bad
      exact advances m
    · refine ⟨j, Abort.drain s, .stopped, ⟨rx.append read, ?_⟩, advances m⟩
      rw [← eq.close]
      exact .stopped more (c.finish eq.close m)
    · obtain ⟨_, _, _, _, _, next⟩ := c.next ok m
      obtain ⟨v, ys, tag, r, le⟩ := ih next (eq.next b) (rx.append read) (by simp; omega) (room ok fits)
      rw [List.append_assoc] at r
      exact ⟨v, _, tag, r, Nat.le_trans (advances m) le⟩

theorem resume (c : Cursor ram x f h status bs es s y k i front) (eq : Boundary h bs s front)
    (rx : Follows d 0 front) (left : Nat) (count : bs.length + left = limit)
    (fits : s.count + 16*left < 2^64) :
    ∃ j xs tag, Receipt ram x f status d limit j xs tag := by
  obtain ⟨j,ys,tag,r,_⟩ := extendPrefix c eq rx left count fits
  exact ⟨j,front ++ ys,tag,r⟩

theorem run (armed : Startup.Armed ram x) (f : Controller.Inputs) (status : Status)
    (d : Nat → UInt8) (limit : Nat) (fits : 16*limit < 2^64) :
    ∃ j xs tag, Receipt ram x f status d limit j xs tag := by
  rcases opening armed f status d with ⟨j,xs,rx,bad⟩ | ⟨h,j,rx,c⟩
  · exact ⟨_,_,_,rx,.opening bad⟩
  · exact resume c (init h) rx limit (Nat.zero_add _) (by simpa [Header.start] using fits)

#print axioms Receipt.unread
#print axioms extendPrefix
#print axioms resume
#print axioms run
end FormLang.Architecture.ServiceResident.Raw
