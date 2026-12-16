import FormLang.Architecture.ServiceResidentHelloStep
import FormLang.Architecture.ServiceResidentHelloDecode

/-! Both endpoint PCs terminate this projection. The RX header and the
caller after RET belong to different instruction windows. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServicePilotWirePoll (Status)

def step (m : Prime.Mem) (st : Status) (s : S) : Option S := do
  if stopped s.pc then none else
    let (op,k) ← fetch m s.pc
    if port s op then some (act m st op k s) else none

def run (m : Prime.Mem) (st : Status) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do run m st n (← step m st s)

variable {m : Prime.Mem} {st : Status} {n k : Nat} {s t u : S}

theorem run_add (m : Prime.Mem) (st : Status) (n k : Nat) (s : S) :
    run m st (n+k) s = (run m st n s).bind (run m st k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,run]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step m st s with
    | none => rfl
    | some t => exact ih t

theorem join (a : run m st n s = some t) (b : run m st k t = some u) :
    run m st (n+k) s = some u := by
  rw [run_add,a]
  exact b

theorem fire {pc w : Nat} {op : Op} (site : fetch m pc = some (op,w))
    (here : s.pc = pc) (go : ¬stopped pc) (ok : port s op = true)
    (rest : run m st n (act m st op w s) = some t) : run m st (n+1) s = some t := by
  have h : step m st s = some (act m st op w s) := by
    unfold step
    rw [here, ite_eq_right go, site]
    change (if port s op then some (act m st op w s) else none) = _
    exact ite_eq_left ok
  rw [run,h]
  exact rest

theorem begin_run (t : Text m) (st : Status) (a : List UInt8) (i ax cx dx : Nat) (z : Bool) :
    run m st 2 (beginAt a i ax cx dx z) = some (polling a i 1000000 ax dx z) := by
  refine fire (at_11e1e2 t) rfl (by decide) rfl ?_
  refine fire (at_11e1e7 t) rfl (by decide) rfl ?_
  rfl

#print axioms run_add
#print axioms join
#print axioms fire
#print axioms begin_run
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
