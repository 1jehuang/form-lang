import FormLang.Architecture.ServiceResidentHelloRun
import FormLang.Architecture.ServiceResidentHelloReturn

/-! One instruction counter from the controller CALL to nonce intake, or,
on greeting failure, through near RET and the first debug OUT. Each transition
executes an instruction. No transition re-seeds memory, fabricates a return
address or consumes fuel simply to switch projections. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open Backend.X64 ServiceResidentWipe
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode renaming bytes → ramBytes

inductive State where
  | setup (p : Prime.S)
  | serial (p : Prime.S) (u : S)
  | scrub (p : Prime.S) (u : S) (v : Scrub.S)

def enter (p : Prime.S) : State :=
  if p.pc = 0x11e1e2 then .serial p (start p) else .setup p

def hand (x : XSt) (ie : Bool) (p : Prime.S) (u : S) : State :=
  let w := returned x p u
  if u.pc = 0x1003da then .scrub p u (Scrub.start u.pc w.r w.zf w.df ie) else .serial p u

def stepAt (x : XSt) (ie : Bool) (st : Status) : State → Option State
  | .setup p => (Prime.step p).map enter
  | .serial p u => (step p.mem st u).map (hand x ie p)
  | .scrub p u v =>
    let m := ramBytes (returned x p u)
    (Scrub.step (Scrub.ram m) (Scrub.live m) v).map (State.scrub p u)

def runAt (x : XSt) (ie : Bool) (st : Status) : Nat → State → Option State
  | 0, s => some s
  | k+1, s => do runAt x ie st k (← stepAt x ie st s)

def launch (x : XSt) (ie : Bool) (st : Status) (n : Nat) :=
  runAt x ie st n (.setup (Prime.start x))

def Done : State → Prop
  | .setup _ => False
  | .serial _ u => u.pc = 0x11e21d
  | .scrub _ _ v => v.out ≠ none

variable {x : XSt} {ie : Bool} {st : Status} {n k : Nat} {s t u : State}

theorem runAt_add (x : XSt) (ie : Bool) (st : Status) (n k : Nat) (s : State) :
    runAt x ie st (n+k) s = (runAt x ie st n s).bind (runAt x ie st k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add, runAt]; rfl
  | succ n ih =>
    rw [Nat.succ_add,runAt,runAt]
    cases stepAt x ie st s with
    | none => rfl
    | some u => exact ih u

theorem link (left : runAt x ie st n s = some t) (right : runAt x ie st k t = some u) :
    runAt x ie st (n+k) s = some u := by
  rw [runAt_add, left]
  exact right

#print axioms runAt_add
#print axioms link
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
