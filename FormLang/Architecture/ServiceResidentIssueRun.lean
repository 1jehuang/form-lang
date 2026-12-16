import FormLang.Architecture.ServiceResidentIssueAct
import FormLang.Architecture.ServiceResidentIssueSites

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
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
structure Safe (i : Nat) (s : S) : Prop where
  inside : Inside s.pc
  permit : ∀ {op k}, fetch s.cpu.m.mem s.pc = some (op,k) → Permit i s.cpu op

def Trail (i : Nat) : Nat → S → S → Prop
  | 0, s, t => s = t
  | n+1, s, t => Safe i s ∧ ∃ u, step s = some u ∧ Trail i n u t

variable {i n k : Nat} {s t u : S}

theorem run_add (n k : Nat) (s : S) : run (n+k) s = (run n s).bind (run k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,run]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step s with
    | none => rfl
    | some t => exact ih t

theorem Trail.run (h : Trail i n s t) : Issue.run n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from h)
  | succ n ih =>
    obtain ⟨_,v,hv,r⟩ := h
    rw [Issue.run,hv]
    exact ih r

theorem Trail.join (a : Trail i n s t) (b : Trail i k t u) : Trail i (n+k) s u := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,show s = t from a]; exact b
  | succ n ih =>
    obtain ⟨ok,v,hv,r⟩ := a
    rw [Nat.succ_add]
    exact ⟨ok,v,hv,ih r⟩

theorem fire {x : XSt} {pc op k} (site : fetch x.m.mem pc = some (op,k))
    (loc : Inside pc) (ok : Permit i x op) :
    Trail i 1 ⟨pc,x⟩ (act op k ⟨pc,x⟩) := by
  have live : ¬exit pc := by unfold Inside at loc; unfold exit; omega
  refine ⟨⟨loc,?_⟩,_,?_,rfl⟩
  · intro i w h
    rw [site] at h
    cases h
    exact ok
  · simp only [step,live,ite_false,site]; rfl

#print axioms run_add
#print axioms Trail.run
#print axioms Trail.join
#print axioms fire

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
