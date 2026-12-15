import FormLang.Architecture.ServicePilotWirePoll
import FormLang.Architecture.ServicePilotWireCut

/-! A buffered cutoff on a single status stream. The log contains only
transferred bytes. For incomplete input or a missing echo the *next* RX
poll must fail before the diagnostic can start. There is no dummy received
byte. A bad length or wrong echo needs no further read. The preceding
transfers (including each indicated reply) must have completed. -/
namespace FormLang.Architecture.ServicePilotPollStop
open ServicePilotWireStop (Reason)
open ServicePilotWireWindow (Block volume)
open ServicePilotWirePoll (Status ByteOp pump ops hello console)
open ServicePilotSerial (transfer)

def plan (log : List Block) := ops (hello :: log)

def waits : Reason → Bool
  | .short | .missing _ => true
  | .oversized | .wrong .. => false

/-- `j` is the first index available to the failure diagnostic. -/
def Finished (s : Status) (why : Reason) (log : List Block) (j : Nat) : Prop :=
  ∃ i, pump s 1000000 0 (plan log) = ⟨i,true,plan log⟩ ∧
    if waits why then transfer s false i 1000000 = (j,false) else j = i

variable {s : Status} {why : Reason} {log : List Block} {j l : Nat}

theorem length (log : List Block) : (plan log).length = 5 + volume log := by
  rw [plan,ServicePilotWirePoll.length]; rfl

theorem Finished.unique (a : Finished s why log j) (b : Finished s why log l) : j = l := by
  obtain ⟨i,front,last⟩ := a
  obtain ⟨i',front',last'⟩ := b
  rw [front] at front'
  cases front'
  split at last <;> rename_i h <;> simp only [h,↓reduceIte] at last'
  · exact (Prod.mk.inj (last.symm.trans last')).1
  · exact last.trans last'.symm

theorem Finished.bound (a : Finished s why log j) :
    j ≤ (5 + volume log + (waits why).toNat) * 1000000 := by
  obtain ⟨i,front,last⟩ := a
  have hi := (ServicePilotWirePoll.account s 1000000 0 (plan log)).limit
  rw [front,length,Nat.zero_add] at hi
  change i ≤ (5 + volume log) * 1000000 at hi
  cases w : waits why <;> rw [w] at last
  · change j = i at last
    exact last ▸ hi
  · have b := ServicePilotSerial.budget s false i 1000000
    change transfer s false i 1000000 = (j,false) at last
    rw [last] at b
    change j ≤ i + 1000000 at b
    change j ≤ (5 + volume log + 1) * 1000000
    rw [Nat.succ_mul]
    exact Nat.le_trans b (Nat.add_le_add_right hi 1000000)

/-- Include the final unanswered receive in the six-exchange polling budget. -/
theorem Finished.cap {n w bs} {c : ServicePilotWireStop.Cut} {log unread j s}
    (poll : Finished s c.reason log j) (wire : ServicePilotWireCut.Stopped n w bs c log unread)
    (six : n ≤ 6) : j ≤ 1649000000 := by
  have attempts := wire.attempts
  have same : ServicePilotWireCut.timeoutReads c.reason = (waits c.reason).toNat := by
    cases c.reason <;> rfl
  rw [same] at attempts
  have budget := poll.bound
  omega

/-- Extending the input after an unanswered receive cannot create any
further completed transfers on that stream. The candidate byte is arbitrary. -/
theorem Finished.unanswered (a : Finished s why log j) (w : waits why)
    (v : UInt8) (tail : List ByteOp) :
    pump s 1000000 0 (plan log ++ (false,v) :: tail) = ⟨j,false,plan log⟩ := by
  obtain ⟨i,front,last⟩ := a
  rw [ite_eq_left w] at last
  rw [ServicePilotWirePoll.append front,pump]
  simp only [last,Bool.false_eq_true,↓reduceIte,List.append_nil]

/-- One realizing environment: never stall TX. RX becomes silent after
all bytes of the transcript have been transferred. This is a witness, not
a hardware progress or latency assumption. -/
def responsive (n : Nat) : Status := fun i => if i < n then 0x21 else 0x20

private theorem prompt (n i fuel : Nat) (bs : List ByteOp) (fit : i+bs.length ≤ n) :
    pump (responsive n) (fuel+1) i bs = ⟨i+bs.length,true,bs⟩ := by
  induction bs generalizing i with
  | nil => rfl
  | cons op bs ih =>
    rw [List.length_cons] at fit
    have read : transfer (responsive n) op.1 i (fuel+1) = (i+1,true) := by
      rw [transfer,show responsive n i = 0x21 from ite_eq_left (by omega)]
      cases op.1 <;> rfl
    rw [pump,read]
    simp only [ite_true,ih (i+1) (by omega),List.length_cons,show i+1+bs.length = i+(bs.length+1) by omega]

private theorem silent (n i fuel : Nat) (hi : n ≤ i) :
    transfer (responsive n) false i fuel = (i+fuel,false) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [transfer,show responsive n i = 0x20 from ite_eq_right (by omega)]
    change transfer (responsive n) false (i+1) fuel = _
    rw [ih _ (by omega),show i+1+fuel = i+fuel.succ by omega]

theorem tx (n j : Nat) : console (responsive n) j = fun _ => true := by
  funext i
  unfold console responsive
  split <;> rfl

theorem realize (why : Reason) (log : List Block) :
    let n := (plan log).length
    Finished (responsive n) why log (n + (waits why).toNat * 1000000) := by
  intro n
  refine ⟨n,?_,?_⟩
  · simpa only [Nat.zero_add] using prompt n 0 999999 (plan log) (by rw [Nat.zero_add]; exact Nat.le_refl n)
  · cases waits why
    · rfl
    · exact silent n n 1000000 (Nat.le_refl n)

#print axioms Finished.unique
#print axioms Finished.bound
#print axioms Finished.cap
#print axioms Finished.unanswered
#print axioms tx
#print axioms realize

end FormLang.Architecture.ServicePilotPollStop
