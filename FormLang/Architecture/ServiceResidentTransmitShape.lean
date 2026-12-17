import FormLang.Architecture.ServiceResidentTransmitRun
import FormLang.Architecture.ServiceResidentTransmitWords
import FormLang.Architecture.ServiceResidentTransmitSites
import FormLang.Architecture.ServiceResidentHelloPoll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Segments with exact PCs and read counts. Only the transient result,
port and condition flag are existential at the end of a segment. -/
def At (st : Status) (n : Nat) (c : Core) (pc i : Nat) (b : Core) (target j : Nat) : Prop :=
  ∀ ax dx z, ∃ a e g, Trail st n (point c pc i ax dx z) (point b target j a e g)

theorem At.join {st : Status} {n k : Nat} {c b v : Core} {p i q j r l : Nat}
    (a : At st n c p i b q j) (e : At st k b q j v r l) :
    At st (n+k) c p i v r l := by
  intro ax dx z
  obtain ⟨a₁,e₁,g₁,s⟩ := a ax dx z
  obtain ⟨a₂,e₂,g₂,t⟩ := e a₁ e₁ g₁
  exact ⟨a₂,e₂,g₂,s.join t⟩

theorem At.idle (st : Status) (c : Core) (pc i : Nat) : At st 0 c pc i c pc i :=
  fun ax dx z => ⟨ax,dx,z,rfl⟩

/-- RCX has to survive the epoch send. Only this poll uses EDI. -/
def attempted (w : Field) (c : Core) (n : Nat) : Core :=
  if w = .epoch then {c with di := 1000000-n} else {c with cx := 1000000-n}

#print axioms At.join
#print axioms At.idle
#print axioms attempted

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
