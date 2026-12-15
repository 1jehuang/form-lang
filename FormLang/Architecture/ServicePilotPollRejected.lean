import FormLang.Architecture.ServicePilotCutStopped
import FormLang.Architecture.ServicePilotCutStability
import FormLang.Architecture.ServicePilotSerialSupply
import FormLang.Architecture.ServicePilotPumpFailure

/-! Resolve a candidate rejection against the actual status stream. A failed
transfer takes precedence over any later parser error. A finite input may
instead be insufficient: a successful RX after the supplied bytes is not a
timeout. There is no such ambiguity with a 1626-byte supply. -/
namespace FormLang.Architecture.ServicePilotPollRejected
open ServicePilotWireWindow (Bytes Block loop)
open ServicePilotWireStop (Refused Cut stop)
open ServicePilotWireCut (Stopped received)
open ServicePilotPollStop (plan waits Finished)
open ServicePilotWirePoll (Status ByteOp pump pump_failure)
open ServicePilotCutBytes (rxBytes)
open ServicePilotCutTx (Balance owed)
open ServicePilotCapture (txBytes)
open ServicePilotMailExamples (serial)
open ServicePilotSerial (transfer)

abbrev front (s : Status) (log : List Block) := pump s 1000000 0 (plan log)

def NeedsByte (s : Status) (bs : Bytes) : Prop :=
  ∃ c log unread i j, Refused 6 serial bs c ∧ Stopped 6 serial bs c log unread ∧
    waits c.reason = true ∧ front s log = ⟨i,true,plan log⟩ ∧
    transfer s false i 1000000 = (j,true)

theorem enough (s : Status) {bs : Bytes} (h : 1626 ≤ bs.length) : ¬ NeedsByte s bs := by
  rintro ⟨_,_,_,_,_,_,wire,w,_⟩
  rw [ServicePilotSerialSupply.no_wait wire h] at w
  contradiction

/-- The candidate cut c may be later than the realized cut a. j is the
first status index not used, including any failed receive at end of input. -/
structure Reached (s : Status) (bs : Bytes) (c : Cut) (log : List Block) (unread : Bytes)
    (a : Cut) (j : Nat) : Prop where
  candidate : Refused 6 serial bs c
  wire : Stopped 6 serial bs c log unread
  cut : stop 6 serial (rxBytes (front s log).moved) = some a
  paid : a.paid <+: c.paid
  bounded : j ≤ 1649000000
  complete : (front s log).success →
    a = c ∧ Finished s c.reason log j ∧ txBytes (front s log).moved = owed serial a
  early : (front s log).success = false → j = (front s log).next ∧
    ∃ bad rest i, plan log = (front s log).moved ++ bad :: rest ∧
      pump s 1000000 0 (front s log).moved = ⟨i,true,(front s log).moved⟩ ∧
      transfer s bad.1 i 1000000 = (j,false) ∧ Balance serial a (front s log).moved bad

variable {s : Status} {bs unread : Bytes} {c a : Cut} {log : List Block} {j : Nat}

private theorem last (ref : Refused 6 serial bs c) (wire : Stopped 6 serial bs c log unread)
    (en : ¬ NeedsByte s bs) (sent : (front s log).success) : ∃ j, Finished s c.reason log j := by
  have moved := (ServicePilotWirePoll.account s 1000000 0 (plan log)).exact.mp sent
  have eq : front s log = ⟨(front s log).next,true,plan log⟩ := by
    rw [← sent,← moved]
  by_cases wait : waits c.reason
  · cases rx : transfer s false (front s log).next 1000000 with
    | mk j ok =>
      cases ok with
      | false => exact ⟨j,_,eq,by rw [ite_eq_left wait]; exact rx⟩
      | true => exact False.elim (en ⟨c,log,unread,_,j,ref,wire,wait,eq,rx⟩)
  · exact ⟨_,_,eq,by rw [ite_eq_right wait]⟩

theorem of_finished (ref : Refused 6 serial bs c) (wire : Stopped 6 serial bs c log unread)
    (done : Finished s c.reason log j) :
    Reached s bs c log unread c j ∧ (front s log).success := by
  obtain ⟨i,eq,_⟩ := id done
  change front s log = _ at eq
  have ok : (front s log).success := by rw [eq]
  refine ⟨⟨ref,wire,?_,List.prefix_refl _,?_,fun _ => ⟨rfl,done,?_⟩,?_⟩,ok⟩
  · rw [eq]
    change stop 6 serial (ServicePilotCutBytes.rxBytes (plan log)) = some c
    rw [plan,ServicePilotCutBytes.rx_ops]
    change stop 6 serial (received log) = some c
    exact ServicePilotStopConverse.recover (ServicePilotCutStability.consumed wire)
      (Nat.le_refl _) (Nat.le_refl _) (by decide)
  · exact done.cap wire (Nat.le_refl _)
  · rw [eq]
    exact ServicePilotCutBytes.tx wire
      (ServicePilotMailStop.realizes ref (Nat.le_refl _) (Nat.le_refl _) (by decide))
  · intro fail
    exact False.elim (Bool.noConfusion (fail.symm.trans ok))

theorem reach (s : Status) (bad : loop 6 serial bs = none) (en : ¬ NeedsByte s bs) :
    ∃ c log unread a j, Reached s bs c log unread a j := by
  obtain ⟨c,cut⟩ := Option.isSome_iff_exists.mp ((ServicePilotWireStop.cutoff_iff
    (w := serial) (n := 6) (Nat.le_refl _) (Nat.le_refl _) (by decide) bs).mpr bad)
  have ref := (ServicePilotWireStop.sound cut (Nat.le_refl _) (Nat.le_refl _) (by decide)).2
  obtain ⟨log,unread,wire⟩ := ServicePilotWireCut.exists_stopped ref (Nat.le_refl _)
    (Nat.le_refl _) (by decide)
  have acct := ServicePilotWirePoll.account s 1000000 0 (plan log)
  cases ok : (front s log).success with
  | false =>
    obtain ⟨op,rest,i,eq,moved,fail⟩ := pump_failure ok
    obtain ⟨a,r,paid,tx⟩ := ServicePilotCutStopped.recover wire (Nat.le_refl _)
      (Nat.le_refl _) (by decide) eq
    refine ⟨c,log,unread,a,(front s log).next,ref,wire,?_,paid,?_,?_,
      fun _ => ⟨rfl,op,rest,i,eq,moved,fail,tx⟩⟩
    · exact ServicePilotStopConverse.recover r (Nat.le_refl _) (Nat.le_refl _) (by decide)
    · apply Nat.le_trans acct.limit
      rw [Nat.zero_add,ServicePilotPollStop.length]
      exact Nat.mul_le_mul_right 1000000 (wire.six (Nat.le_refl _))
    · intro nope
      exact False.elim (Bool.noConfusion (ok.symm.trans nope))
  | true =>
    obtain ⟨j,done⟩ := last ref wire en ok
    exact ⟨c,log,unread,c,j,(of_finished ref wire done).1⟩

#print axioms of_finished
#print axioms enough
#print axioms reach
end FormLang.Architecture.ServicePilotPollRejected
