import FormLang.Architecture.ServiceResidentNonceStep
import FormLang.Architecture.ServiceResidentNonceDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64
open ServicePilotWirePoll (Status)

def step (st d : Status) (s : S) : Option S := do
  if stopped s.pc then none else
    let (op,k) ← fetch s.base.m.mem s.pc
    if port s op then some (act st d op k s) else none

def run (st d : Status) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do run st d n (← step st d s)

variable {st d : Status} {n k : Nat} {s t u : S}

theorem run_add (st d : Status) (n k : Nat) (s : S) :
    run st d (n+k) s = (run st d n s).bind (run st d k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,run]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step st d s with
    | none => rfl
    | some t => exact ih t

theorem join (a : run st d n s = some t) (b : run st d k t = some u) :
    run st d (n+k) s = some u := by
  rw [run_add,a]
  exact b

theorem fire {pc w : Nat} {op : Op} (site : fetch s.base.m.mem pc = some (op,w))
    (here : s.pc = pc) (go : ¬stopped pc) (ok : port s op = true)
    (rest : run st d n (act st d op w s) = some t) : run st d (n+1) s = some t := by
  have h : step st d s = some (act st d op w s) := by
    unfold step
    rw [here, ite_eq_right go, site]
    change (if port s op then some (act st d op w s) else none) = _
    exact ite_eq_left ok
  rw [run,h]
  exact rest

theorem begin_run {x : XSt} (t : Text x.m.mem) (st d : Status) (r i ax cx dx : Nat) (z : Bool) :
    run st d 2 (beginAt x r i ax cx dx z) = some (polling x r i 1000000 ax dx z) := by
  refine fire (at_11e222 t) rfl (by decide) rfl ?_
  refine fire (at_11e227 t) rfl (by decide) rfl ?_
  rfl

#print axioms run_add
#print axioms join
#print axioms fire
#print axioms begin_run
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
