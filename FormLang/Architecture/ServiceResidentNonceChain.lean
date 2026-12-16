import FormLang.Architecture.ServiceResidentNonceRun
import FormLang.Architecture.ServiceResidentHelloTimeline

/-! Extend the linked greeting without an extra transition at the boundary.
A serial error is handled directly by Hello. The RX window returns its own
live RAM to the same terminal scrub. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentWipe
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)

def returned (x : XSt) (p : Prime.S) (v : S) :=
  Hello.returned x {p with mem := v.base.m.mem} v.toS

inductive State where
  | prior (h : Hello.State)
  | intake (p : Prime.S) (v : S)
  | refusal (p : Prime.S) (v : S) (w : Scrub.S)

def enter (x : XSt) : Hello.State → State
  | .serial p u => if u.pc = 0x11e21d then .intake p (start (Prime.arrive x p) u)
    else .prior (.serial p u)
  | h => .prior h

def hand (x : XSt) (ie : Bool) (p : Prime.S) (v : S) : State :=
  let w := returned x p v
  if v.pc = 0x1003da then .refusal p v (Scrub.start v.pc w.r w.zf w.df ie) else .intake p v

def stepAt (x : XSt) (ie : Bool) (st d : Status) : State → Option State
  | .prior h => (Hello.stepAt x ie st h).map (enter x)
  | .intake p v => (step st d v).map (hand x ie p)
  | .refusal p v w =>
    let m := bytes (returned x p v)
    (Scrub.step (Scrub.ram m) (Scrub.live m) w).map (State.refusal p v)

def runAt (x : XSt) (ie : Bool) (st d : Status) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do runAt x ie st d n (← stepAt x ie st d s)

def launch (x : XSt) (ie : Bool) (st d : Status) (n : Nat) :=
  runAt x ie st d n (.prior (.setup (Prime.start x)))

def Done : State → Prop
  | .prior h => Hello.Done h
  | .intake _ v => v.pc = 0x11e265
  | .refusal _ _ w => w.out ≠ none

def reads : State → Nat
  | .prior h => Hello.count h
  | .intake _ v | .refusal _ v _ => v.reads

def cursor : State → Nat
  | .prior _ => 0
  | .intake _ v | .refusal _ v _ => v.rx

variable {x : XSt} {ie : Bool} {st d : Status} {n k : Nat} {s t u : State}

theorem runAt_add (x : XSt) (ie : Bool) (st d : Status) (n k : Nat) (s : State) :
    runAt x ie st d (n+k) s = (runAt x ie st d n s).bind (runAt x ie st d k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,runAt]; rfl
  | succ n ih =>
    rw [Nat.succ_add,runAt,runAt]
    cases stepAt x ie st d s with
    | none => rfl
    | some t => exact ih t

theorem link (a : runAt x ie st d n s = some t) (b : runAt x ie st d k t = some u) :
    runAt x ie st d (n+k) s = some u := by
  rw [runAt_add,a]
  exact b

#print axioms runAt_add
#print axioms link
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
