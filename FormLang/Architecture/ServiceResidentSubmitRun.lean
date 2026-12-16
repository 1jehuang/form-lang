import FormLang.Architecture.ServiceResidentSubmitStep
import FormLang.Architecture.ServiceResidentSubmitSites
import FormLang.Architecture.ServiceResidentSubmitKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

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
  location : site s.pc
  data : ∀ {op w}, fetch s.base.m.mem s.pc = some (op,w) → Permit s op

/-- Evidence about the existing step. This is a logical trace, not a
second interpreter or a guard that can block an unsafe step. -/
def Trail (st d : Status) : Nat → S → S → Prop
  | 0, s, t => s = t
  | n+1, s, t => Access s ∧ ∃ u, step st d s = some u ∧ Trail st d n u t

theorem Trail.run (h : Trail st d n s t) : Submit.run st d n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from h)
  | succ n ih =>
    obtain ⟨_,v,hv,r⟩ := h
    rw [Submit.run,hv]
    exact ih r

theorem Trail.join (a : Trail st d n s t) (b : Trail st d k t u) : Trail st d (n+k) s u := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,show s = t from a]; exact b
  | succ n ih =>
    obtain ⟨ok,v,hv,r⟩ := a
    rw [Nat.succ_add]
    exact ⟨ok,v,hv,ih r⟩

theorem logStep {pc w : Nat} {op : Op} (site : fetch s.base.m.mem pc = some (op,w))
    (here : s.pc = pc) (bounds : Submit.site pc) (ok : port s op = true)
    (data : Permit s op) (rest : Trail st d n (act st d op w s) t) : Trail st d (n+1) s t := by
  have go : ¬stopped pc := by unfold stopped; unfold Submit.site at bounds; omega
  refine ⟨⟨by rw [here]; exact bounds,?_⟩,_,?_,rest⟩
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


/-- Runs between two actual intake instruction addresses, tracking ECX
and the two input cursors. The remaining volatile registers may vary. -/
def At (st d : Status) (n : Nat) (c : Core) (pc i cx : Nat) (b : Core) (target j u : Nat) : Prop :=
  ∀ ax dx z f, ∃ a e g h, Trail st d n (point c pc i ax cx dx z f) (point b target j a u e g h)

theorem At.join {st d : Status} {n k : Nat} {c b v : Core} {p i x q j y r l w : Nat}
    (a : At st d n c p i x b q j y) (e : At st d k b q j y v r l w) :
    At st d (n+k) c p i x v r l w := by
  intro ax dx z f
  obtain ⟨a₁,e₁,g₁,h₁,s⟩ := a ax dx z f
  obtain ⟨a₂,e₂,g₂,h₂,t⟩ := e a₁ e₁ g₁ h₁
  exact ⟨a₂,e₂,g₂,h₂,s.join t⟩


#print axioms At.join

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
