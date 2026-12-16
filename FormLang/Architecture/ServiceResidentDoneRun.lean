import FormLang.Architecture.ServiceResidentDoneStep
import FormLang.Architecture.ServiceResidentDoneDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

def step (st : Status) (s : S) : Option S := do
  if s.pc = 0x11e450 then none else
    let (op,k) ← fetch s.base.m.mem s.pc
    if port s op then some (act st op k s) else none

def run (st : Status) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do run st n (← step st s)

variable {st : Status} {n k : Nat} {s t u : S}

theorem run_add (st : Status) (n k : Nat) (s : S) :
    run st (n+k) s = (run st n s).bind (run st k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,run]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step st s with
    | none => rfl
    | some t => exact ih t

#print axioms run_add

def Site (pc : Nat) : Prop :=
  (0x11e989 ≤ pc ∧ pc < 0x11e9b8) ∨ (0x11eb64 ≤ pc ∧ pc < 0x11ebac) ∨
  (0x11ebf4 ≤ pc ∧ pc < 0x11ec19)

structure Access (s : S) : Prop where
  code : Site s.pc
  data : ∀ {op w}, fetch s.base.m.mem s.pc = some (op,w) → Permit s op

/-- Evidence about the existing step. This is a logical trace, not a
second interpreter or a guard that can block an unsafe step. -/
def Trail (st : Status) : Nat → S → S → Prop
  | 0, s, t => s = t
  | n+1, s, t => Access s ∧ ∃ u, step st s = some u ∧ Trail st n u t

theorem Trail.run (h : Trail st n s t) : Done.run st n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from h)
  | succ n ih =>
    obtain ⟨_,v,hv,r⟩ := h
    rw [Done.run,hv]
    exact ih r

theorem Trail.join (a : Trail st n s t) (b : Trail st k t u) : Trail st (n+k) s u := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,show s = t from a]; exact b
  | succ n ih =>
    obtain ⟨ok,v,hv,r⟩ := a
    rw [Nat.succ_add]
    exact ⟨ok,v,hv,ih r⟩

theorem logStep {pc w : Nat} {op : Op} (site : fetch s.base.m.mem pc = some (op,w))
    (here : s.pc = pc) (bounds : Site pc) (ok : port s op = true)
    (data : Permit s op) (rest : Trail st n (act st op w s) t) : Trail st (n+1) s t := by
  have go : pc ≠ 0x11e450 := by unfold Site at bounds; omega
  refine ⟨⟨by rw [here]; exact bounds,?_⟩,_,?_,rest⟩
  · intro op' k h
    rw [here,site] at h
    cases h
    exact data
  · unfold step
    rw [here, ite_eq_right go, site]
    change (if port s op then some (act st op w s) else none) = _
    exact ite_eq_left ok

#print axioms Trail.run
#print axioms Trail.join
#print axioms logStep

end FormLang.Architecture.ServiceResidentWitnessElf.Done
