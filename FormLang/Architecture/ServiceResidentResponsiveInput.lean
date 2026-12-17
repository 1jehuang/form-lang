import FormLang.Architecture.ServiceResidentBootstrap

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source Run log Endpoint Released)
/-- The environment may report a line error instead of supplying data.
Only clean RX misses require an interrupt offer. TX-ready, a successful
request, a uniform latency or a physical delivery time are not assumed. -/
structure ResponsiveInput (st : Status) (irq : Mask.Supply) : Prop where
  eventual : ∀ i, ∃ n, ¬ Traffic.Quiet st false i n
  wake : ∀ i, Traffic.Quiet st false i 1 → Mask.Offered irq i

/-- An optional quantitative constraint on the status tape: at most cap
consecutive clean RX misses, even at absolute offsets in later batches. -/
def Window (st : Status) (cap : Nat) := ∀ i, ¬ Traffic.Quiet st false i (cap+1)

theorem supplied {st irq cap} (finite : Window st cap)
    (wake : ∀ i, Traffic.Quiet st false i 1 → Mask.Offered irq i) : ResponsiveInput st irq :=
  ⟨fun i => ⟨cap+1,finite i⟩, wake⟩

/-- Projected costs. Only a final mask can incur the DONE writer. -/
def pickLimit (cap : Nat) := 8*cap + 8000035
def readerLimit (cap : Nat) := pickLimit cap + 96000085
def initialLimit (cap : Nat) := 2288003416 + pickLimit cap + 34560070000 + 20532

def sessionLimit (cap turns : Nat) :=
  43504555506 + 41312552167 * turns + (turns+1)*pickLimit cap + 96000085

def limit (cap : Nat) := sessionLimit cap (2^64-1)

#print axioms ResponsiveInput
#print axioms Window
#print axioms supplied
#print axioms pickLimit
#print axioms readerLimit
#print axioms initialLimit
#print axioms sessionLimit
#print axioms limit

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
