import FormLang.Architecture.ServiceResidentMaskRun
import FormLang.Architecture.ServiceResidentMaskRead
import FormLang.Architecture.ServiceResidentMaskSites
import FormLang.Architecture.ServiceResidentMaskPoll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Runs between two actual mask instruction addresses, tracking ECX
and the two input cursors. The remaining volatile registers may vary. -/
def At (st d : Status) (n : Nat) (c : Core) (pc i cx : Nat) (b : Core) (target j u : Nat) : Prop :=
  ∀ ax dx z f, ∃ a e g h, Trail st d n (point c pc i ax cx dx z f) (point b target j a u e g h)

theorem At.join {st d : Status} {n k : Nat} {c b v : Core} {p i x q j y r l w : Nat}
    (a : At st d n c p i x b q j y) (e : At st d k b q j y v r l w) :
    At st d (n+k) c p i x v r l w := by
  intro ax dx z f
  obtain ⟨a₁,e₁,g₁,h₁,s⟩ := a ax dx z f
  obtain ⟨a₂,e₂,g₂,h₂,t⟩ := e a₁ e₁ g₁ h₁
  exact ⟨a₂,e₂,g₂,h₂,s.join t⟩

def pins (c : Core) (m : Nat) := {c with bp := m, base := c.base.set 13 (m%2^32)}

def got (c : Core) (v : UInt8) :=
  {c with bp := c.bp+1, rx := c.rx+1, base := ServiceResidentPacked.store c.base c.bp v}

def called (c : Core) := {c with base := c.base.setM 0x11af88 0x11e484, sp := 0x11af88}

def miss (st : Status) (i : Nat) := st i &&& 0x1e = 0 ∧ st i &&& 1 = 0

#print axioms At.join
#print axioms got
#print axioms called

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
