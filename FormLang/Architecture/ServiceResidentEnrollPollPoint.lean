import FormLang.Architecture.ServiceResidentEnrollRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

def Field.test : Field → Nat
  | .mask => 0x11e280 | .epoch => 0x11e2e0 | .fuel => 0x11e370
  | .ready => 0x11e330 | .echo => 0x11e3c0

def Field.decPC : Field → Nat
  | .mask => 0x11e284 | .epoch => 0x11e2e4 | .fuel => 0x11e374
  | .ready => 0x11e334 | .echo => 0x11e3c4

/-- Inputs after the first four LSR instructions. The TX loops take
one more jump on line error, the RX loops fall through. -/
def saw (q : Field) (c : Core) (i ax k : Nat) (f : Bool) :=
  point c q.test i ax k 0x3fd true f

def quiet (q : Field) (c : Core) (i ax k : Nat) (f : Bool) :=
  point c q.decPC i ax k 0x3fd true f

def pending (q : Field) (c : Core) (i ax k : Nat) (f : Bool) :=
  point c q.transfer i ax k 0x3fd false f

def reset (q : Field) (c : Core) (i ax k : Nat) (f : Bool) :=
  point c q.sense i ax k 0x3fd false f

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
