import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentEnrollCuts
import FormLang.Architecture.ServiceResidentNonce

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

/-- Continue exactly where the previous projected CALL-to-nonce run left off.
There is no synthetic transition at either cut. Only the failure arm of the
new stage retires the resident cleanup sequence here. -/
inductive State where
  | prior (v : Nonce.State)
  | header (v : S)
  | refusal (v : S) (w : Scrub.S)

def enter : Nonce.State → State
  | .intake p v => if v.pc = 0x11e265 then .header (start v) else .prior (.intake p v)
  | v => .prior v

def hand (ie : Bool) (v : S) : State :=
  let w := machine v
  if v.pc = 0x1003da then .refusal v (Scrub.start v.pc w.r w.zf w.df ie) else .header v

def stepAt (x : XSt) (ie : Bool) (st d : Status) : State → Option State
  | .prior v => (Nonce.stepAt x ie st d v).map enter
  | .header v => (step st d v).map (hand ie)
  | .refusal v w =>
    let m := bytes (machine v)
    (Scrub.step (Scrub.ram m) (Scrub.live m) w).map (State.refusal v)

def runAt (x : XSt) (ie : Bool) (st d : Status) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do runAt x ie st d n (← stepAt x ie st d s)

def launch (x : XSt) (ie : Bool) (st d : Status) (n : Nat) :=
  runAt x ie st d n (.prior (.prior (.setup (Prime.start x))))

def Done : State → Prop
  | .prior v => Nonce.Done v
  | .header v => v.pc = 0x11e428
  | .refusal _ w => w.out ≠ none

def reads : State → Nat
  | .prior v => Nonce.reads v
  | .header v | .refusal v _ => v.reads

def cursor : State → Nat
  | .prior v => Nonce.cursor v
  | .header v | .refusal v _ => v.rx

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

structure Timeline (x : XSt) (ie : Bool) (st d : Status) (n : Nat) (t : State) : Prop where
  actual : launch x ie st d n = some t
  done : Done t
  exact : ∀ k, (∃ v, launch x ie st d k = some v ∧ Done v) ↔ k = n
  past : ∀ k, n < k → launch x ie st d k = none
  cuts : ∀ k, k ≤ n → ∃ v, launch x ie st d k = some v ∧ runAt x ie st d (n-k) v = some t ∧
    (k < n → ¬Done v) ∧ reads v ≤ reads t ∧ cursor v ≤ cursor t ∧
    ∀ alt data, (∀ q, q < reads v → alt q = st q) → (∀ q, q < cursor v → data q = d q) →
      launch x ie alt data k = some v

#print axioms runAt_add
#print axioms link

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
