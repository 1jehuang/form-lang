import FormLang.Architecture.ServiceResidentDoneDrive
import FormLang.Architecture.ServiceResidentEnrollOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

/-- One projection through the first packet selection or through OUT.
Admission of a nonempty batch is the boundary, not a claim about that code.
Earlier startup failures retain their original cleanup machine. -/
inductive State where
  | before (v : Enroll.State)
  | active (s : S)
  | scrub (s : S) (w : Scrub.S)

def arrive : Enroll.State → State
  | .header s => if s.pc = 0x11e428 then .active s else .before (.header s)
  | v => .before v

def hand (ie : Bool) (s : S) : State :=
  let w := machine s
  if s.pc = 0x1003da then .scrub s (Scrub.start s.pc w.r w.zf w.df ie) else .active s

def stepAt (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) : State → Option State
  | .before v => (Enroll.stepAt x ie st d v).map arrive
  | .active s => (tick st d f s).map (hand ie)
  | .scrub s w =>
    let m := bytes (machine s)
    (Scrub.step (Scrub.ram m) (Scrub.live m) w).map (State.scrub s)

def runAt (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do runAt x ie st d f n (← stepAt x ie st d f s)

def launch (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (n : Nat) :=
  runAt x ie st d f n (.before (.prior (.prior (.setup (Prime.start x)))))

def Terminal : State → Prop
  | .before v => Enroll.Done v
  | .active s => s.pc = 0x11e4c0
  | .scrub _ w => w.out ≠ none

theorem runAt_add (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (n k : Nat) (s : State) :
    runAt x ie st d f (n+k) s = (runAt x ie st d f n s).bind (runAt x ie st d f k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,runAt]; rfl
  | succ n ih =>
    rw [Nat.succ_add,runAt,runAt]
    cases stepAt x ie st d f s with
    | none => rfl
    | some t => exact ih t

theorem link {x ie st d f n k s t u} (a : runAt x ie st d f n s = some t)
    (b : runAt x ie st d f k t = some u) : runAt x ie st d f (n+k) s = some u := by
  rw [runAt_add,a]
  exact b

#print axioms runAt_add
#print axioms link

end FormLang.Architecture.ServiceResidentWitnessElf.Done
