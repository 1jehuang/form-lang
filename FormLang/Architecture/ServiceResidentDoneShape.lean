import FormLang.Architecture.ServiceResidentDoneRun
import FormLang.Architecture.ServiceResidentDoneSites
import FormLang.Architecture.ServiceResidentDoneBytes
import FormLang.Architecture.ServiceResidentHelloPoll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Runs between two actual DONE instruction addresses, tracking ECX
and the two input cursors. The remaining volatile registers may vary. -/
def At (st : Status) (n : Nat) (c : Core) (pc i cx : Nat) (b : Core) (target j u : Nat) : Prop :=
  ∀ ax dx z f, ∃ a e g h, Trail st n (point c pc i ax cx dx z f) (point b target j a u e g h)

theorem At.join {st : Status} {n k : Nat} {c b v : Core} {p i x q j y r l w : Nat}
    (a : At st n c p i x b q j y) (e : At st k b q j y v r l w) :
    At st (n+k) c p i x v r l w := by
  intro ax dx z f
  obtain ⟨a₁,e₁,g₁,h₁,s⟩ := a ax dx z f
  obtain ⟨a₂,e₂,g₂,h₂,t⟩ := e a₁ e₁ g₁ h₁
  exact ⟨a₂,e₂,g₂,h₂,s.join t⟩

def Field.afterTest : Field → Nat
  | .banner => 0x11e9a0
  | .count => 0x11eb94

def Field.afterByte (w : Field) (k : Nat) := if k+1 = w.size then w.next else w.beginPC

def init (c : Core) (w : Field) := {c with si := w.base}
def attempted (c : Core) (n : Nat) := {c with di := 1000000-n}
def wrote (c : Core) (b : UInt8) := {c with si := c.si+1, sent := c.sent ++ [b]}

instance (p : Nat) : Decidable (Site p) := by unfold Site; infer_instance

#print axioms At.join
#print axioms wrote

end FormLang.Architecture.ServiceResidentWitnessElf.Done
