import FormLang.Architecture.ServiceResidentMaskStep
import FormLang.Architecture.ServiceResidentMaskDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

instance (pc : Nat) : Decidable (stopped pc) := by unfold stopped; infer_instance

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

#print axioms run_add

structure Access (s : S) : Prop where
  lo : 0x11e428 ≤ s.pc
  hi : s.pc < 0x11e4c0
  data : ∀ {op w}, fetch s.base.m.mem s.pc = some (op,w) → Permit s op

/-- Evidence about the existing step. This is a logical trace, not a
second interpreter or a guard that can block an unsafe step. -/
def Trail (st d : Status) : Nat → S → S → Prop
  | 0, s, t => s = t
  | n+1, s, t => Access s ∧ ∃ u, step st d s = some u ∧ Trail st d n u t

theorem Trail.run (h : Trail st d n s t) : Mask.run st d n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from h)
  | succ n ih =>
    obtain ⟨_,v,hv,r⟩ := h
    rw [Mask.run,hv]
    exact ih r

theorem Trail.join (a : Trail st d n s t) (b : Trail st d k t u) : Trail st d (n+k) s u := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,show s = t from a]; exact b
  | succ n ih =>
    obtain ⟨ok,v,hv,r⟩ := a
    rw [Nat.succ_add]
    exact ⟨ok,v,hv,ih r⟩

theorem logStep {pc w : Nat} {op : Op} (site : fetch s.base.m.mem pc = some (op,w))
    (here : s.pc = pc) (bounds : 0x11e428 ≤ pc ∧ pc < 0x11e4c0) (ok : port s op = true)
    (data : Permit s op) (rest : Trail st d n (act st d op w s) t) : Trail st d (n+1) s t := by
  have go : ¬stopped pc := by unfold stopped; omega
  refine ⟨⟨by rw [here]; exact bounds.1,by rw [here]; exact bounds.2,?_⟩,_,?_,rest⟩
  · intro op' k h
    rw [here,site] at h
    cases h
    exact data
  · unfold step
    rw [here, ite_eq_right go, site]
    change (if port s op then some (act st d op w s) else none) = _
    exact ite_eq_left ok

#print axioms Trail.run
#print axioms Trail.join
#print axioms logStep

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
