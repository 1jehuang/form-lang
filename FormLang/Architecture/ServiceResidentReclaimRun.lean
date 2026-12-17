import FormLang.Architecture.ServiceResidentReclaimAct
import FormLang.Architecture.ServiceResidentReclaimSites
import FormLang.Architecture.ServiceResidentReclaimText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
instance (p : Nat) : Decidable (exit p) := by unfold exit; infer_instance

def step (s : S) : Option S := do
  if exit s.pc then none else
    let (op,k) ← fetch s.cpu.m.mem s.pc
    some (act op k s)

def run : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do run n (← step s)

/-- The proof tracks the actual fetched instruction and establishes each
access independently. The interpreter itself does not test these invariants. -/
structure Safe (s : S) : Prop where
  inside : ¬exit s.pc
  range : 0x11e713 ≤ s.pc ∧ s.pc < 0x11e784
  leaves : ∀ {k}, fetch s.cpu.m.mem s.pc = some (.call,k) → exit (s.pc+k-0x1e06c)
  permit : ∀ {op k}, fetch s.cpu.m.mem s.pc = some (op,k) → Permit s.cpu op

def Trail : Nat → S → S → Prop
  | 0, s, t => s = t
  | n+1, s, t => Safe s ∧ ∃ u, step s = some u ∧ Trail n u t

variable {n k : Nat} {s t u : S}

theorem run_add (n k : Nat) (s : S) : run (n+k) s = (run n s).bind (run k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,run]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step s with
    | none => rfl
    | some t => exact ih t

theorem Trail.run (h : Trail n s t) : Reclaim.run n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from h)
  | succ n ih =>
    obtain ⟨_,v,hv,r⟩ := h
    rw [Reclaim.run,hv]
    exact ih r

theorem Trail.join (a : Trail n s t) (b : Trail k t u) : Trail (n+k) s u := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,show s = t from a]; exact b
  | succ n ih =>
    obtain ⟨ok,v,hv,r⟩ := a
    rw [Nat.succ_add]
    exact ⟨ok,v,hv,ih r⟩

theorem fire {x : XSt} {pc op k} (site : fetch x.m.mem pc = some (op,k))
    (live : ¬exit pc ∧ (0x11e713 ≤ pc ∧ pc < 0x11e784) ∧
      (op = .call → exit (pc+k-0x1e06c))) (ok : Permit x op) :
    Trail 1 ⟨pc,x⟩ (act op k ⟨pc,x⟩) := by
  obtain ⟨live,range,leaves⟩ := live
  refine ⟨⟨live,range,?_,?_⟩,_,?_,rfl⟩
  · intro w h
    rw [site] at h
    cases h
    exact leaves rfl
  · intro i w h
    rw [site] at h
    cases h
    exact ok
  · simp only [step,live,ite_false,site]; rfl

#print axioms run_add
#print axioms Trail.run
#print axioms Trail.join
#print axioms fire

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
