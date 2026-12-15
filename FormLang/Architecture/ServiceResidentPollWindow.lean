import FormLang.Architecture.ServiceResidentAbortHeader
import FormLang.Architecture.ServiceResidentAbortSilent

/-! One low mask byte may wait unboundedly. All other line-status reads
are counted, including the failed poll. These are completed port samples,
not device liveness. Successful inputs use the scheduled byte. -/
namespace FormLang.Architecture.ServiceResident.ResidentPoll
open Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk idles)
open ServicePilotWirePoll (Status pump)

variable {h : Header} {s : State} {b : Batch} {status : Status} {i j : Nat}
  {ops xs : List Op} {pass : Bool}

/-- Refusal means the first unsuccessful operation, not a short execution
cut that might resume. Even changing all later samples or extending the
schedule cannot alter the result. -/
structure Refusal (status : Status) (i : Nat) (ops : List Op) (j : Nat) (xs : List Op) : Prop where
  run : Walk status i ops j false xs
  failed : ∃ k op rest, ops = xs ++ op::rest ∧ Walk status i xs k true xs ∧
    Traffic.Poll status k op j false ∧
    (if op.waits then ∃ n, j = k+n+1 ∧ Traffic.Quiet status false k n ∧
       status (k+n) &&& 0x1e ≠ 0 ∧ Traffic.idleAt status k n = 0x48b
     else Abort.Cause status op.transmit k j)
  stable : ∀ (t : Status), (∀ n, i ≤ n → n < j → t n = status n) →
    ∀ tail k pass ys, Walk t i (ops ++ tail) k pass ys → k = j ∧ pass = false ∧ ys = xs

theorem refusal (bad : Walk status i ops j false xs) : Refusal status i ops j xs := by
  refine ⟨bad,?_,fun _ agree tail _ _ _ other => Abort.no_later bad agree tail other⟩
  obtain ⟨k,op,rest,eq,moved,poll⟩ := bad.failed
  refine ⟨k,op,rest,eq,moved,poll,?_⟩
  cases op with
  | idle a => exact Abort.idle_error poll
  | tx a | rx a => exact (Abort.cause (by rfl)).mp poll

/-- The executable pump starts at the actual cursor after the low byte,
never at a fresh oracle. -/
structure Meter (status : Status) (i : Nat) (ops : List Op) (cap j : Nat)
    (pass : Bool) (xs : List Op) : Prop where
  run : Walk status i ops j pass xs
  full : pass = true → xs = ops
  timed : ∃ a tail, ops = .idle a :: tail ∧ tail.length ≤ cap ∧
    Abort.Window status i a tail j pass xs

def Idle (status : Status) (i : Nat) (ops : List Op) : Prop :=
  (∀ n, Traffic.Quiet status false i n) ∧ ∀ j pass xs, ¬ Walk status i ops j pass xs

theorem measure {a : UInt8} {tail : List Op} {cap : Nat}
    (eq : ops = .idle a :: tail) (fixed : idles tail = 0) (lt : tail.length ≤ cap)
    (status : Status) (i : Nat) :
    Idle status i ops ∨ ∃ j pass xs, Meter status i ops cap j pass xs := by
  subst ops
  rcases Abort.clock status i a tail fixed with idle | ⟨j,pass,xs,path,time,ok⟩
  · exact .inl idle
  · exact .inr ⟨j,pass,xs,path,ok,a,tail,rfl,lt,time⟩

theorem turn (ok : Batch.Valid h s b) (status : Status) (i : Nat) :
    Idle status i (Traffic.turn h s b) ∨
      ∃ j pass xs, Meter status i (Traffic.turn h s b) 5165 j pass xs := by
  let tail := Traffic.receive b.bytes.tail ++ Traffic.exchange h.nonce (play s b).entries ++
    Traffic.advance (play s b).after.count
  have eq : Traffic.turn h s b = .idle (UInt8.ofNat b.mask) :: tail := rfl
  refine measure eq ?_ ?_ status i
  · simp only [tail,Traffic.advance,Traffic.idles_append,Traffic.receive_fixed,
      (Traffic.exchange_exact _ _).2.2,Traffic.send_fixed,Nat.zero_add]
  · have limit := (Traffic.batch_exact ok).limit
    rw [← (Traffic.turn_cost ok).1,eq,List.length_cons] at limit; omega

theorem drain (s : State) (status : Status) (i : Nat) :
    Idle status i (Abort.drain s) ∨ ∃ j pass xs, Meter status i (Abort.drain s) 13 j pass xs := by
  let tail := Traffic.receive [0] ++ Traffic.send (done s.count)
  have eq : Abort.drain s = .idle 0 :: tail := rfl
  refine measure eq ?_ ?_ status i
  · simp only [tail,Traffic.idles_append,Traffic.receive_fixed,Traffic.send_fixed,Nat.zero_add]
  · simp [tail,Traffic.receive,Traffic.send,Stream.done_length]

/-- No idle polling before the first READY marker. -/
structure HeaderMeter (status : Status) (h : Header) (j : Nat) (pass : Bool) (xs : List Op) : Prop where
  run : Walk status 0 (Traffic.startup h) j pass xs
  full : pass = true → xs = Traffic.startup h
  timed : pump status 1000000 0 (Traffic.project (Traffic.startup h)) = ⟨j,pass,Traffic.project xs⟩
  bound : j ≤ 286*1000000

theorem header (ok : h.Valid) (status : Status) : ∃ j pass xs, HeaderMeter status h j pass xs := by
  obtain ⟨_,limit,fixed⟩ := Abort.header_shape ok
  obtain ⟨j,pass,xs,walk,_,_,full⟩ := Abort.finite status 0 _ fixed
  obtain ⟨ys,run,moved,cap⟩ := Traffic.bounded_walk status 0 fixed
  obtain ⟨time,result,rfl⟩ := walk.unique run
  refine ⟨j,pass,_,walk,full,?_,?_⟩
  · rw [time,result,moved]
  · rw [time]; omega

#print axioms refusal
#print axioms measure
#print axioms turn
#print axioms drain
#print axioms header
end FormLang.Architecture.ServiceResident.ResidentPoll
