import FormLang.Architecture.ServiceResidentNotifyDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
/-- Both loops use DONE's common IN, OUT, load, counter and branch semantics.
Only the marker, register-sourced ports and reader address differ. -/
def act (st : Status) (op : Op) (k : Nat) (s : S) : S :=
  let t := {s with pc := s.pc+k}
  match op with
  | .banner => {t with si := 0x1007d3}
  | .cmpBanner => {t with zf := s.si == 0x1007d7}
  | .status3 => {t with dx := s.bx % 2^32}
  | .data12 => {t with dx := s.r12 % 2^32}
  | .lea => Enroll.act st st .addrBP k s
  | .common i => Done.act st i k s

def port (s : S) : Op → Bool
  | .common i => Done.port s i
  | _ => true

def exit (pc : Nat) := pc = 0x11e428 ∨ pc = 0x11e450
instance (pc : Nat) : Decidable (exit pc) := by unfold exit; infer_instance

def step (st : Status) (s : S) : Option S := do
  if exit s.pc then none else
    let (op,k) ← fetch s.base.m.mem s.pc
    if port s op then some (act st op k s) else none

def run (st : Status) : Nat → S → Option S
  | 0,s => some s
  | n+1,s => do run st n (← step st s)

def Site (pc : Nat) := (0x11eb26 ≤ pc ∧ pc < 0x11eb51) ∨
  (0x11ebac ≤ pc ∧ pc < 0x11ebf4) ∨ (0x11ec19 ≤ pc ∧ pc < 0x11ec35) ∨
  (0x11e41e ≤ pc ∧ pc < 0x11e428)
instance (pc : Nat) : Decidable (Site pc) := by unfold Site; infer_instance

/-- Access safety is proved, not a check added to the interpreter. -/
def Permit (s : S) : Op → Prop
  | .common .load => (0x1007d3 ≤ Enroll.prev s.si ∧ Enroll.prev s.si < 0x1007d7) ∨
      (0x11b400 ≤ Enroll.prev s.si ∧ Enroll.prev s.si < 0x11b408)
  | _ => True

structure Access (s : S) : Prop where
  code : Site s.pc
  data : ∀ {op k}, fetch s.base.m.mem s.pc = some (op,k) → Permit s op

def Trail (st : Status) : Nat → S → S → Prop
  | 0,s,t => s = t
  | n+1,s,t => Access s ∧ ∃ u, step st s = some u ∧ Trail st n u t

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

theorem Trail.run (p : Trail st n s t) : Notify.run st n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from p)
  | succ n ih =>
    obtain ⟨_,v,h,r⟩ := p
    rw [Notify.run,h]
    exact ih r

theorem Trail.join (p : Trail st n s t) (q : Trail st k t u) : Trail st (n+k) s u := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,show s = t from p]; exact q
  | succ n ih =>
    obtain ⟨ok,v,h,r⟩ := p
    rw [Nat.succ_add]
    exact ⟨ok,v,h,ih r⟩

theorem logStep {pc w : Nat} {op : Op} (site : fetch s.base.m.mem pc = some (op,w))
    (here : s.pc = pc) (bounds : Site pc) (ok : port s op = true)
    (data : Permit s op) (rest : Trail st n (act st op w s) t) : Trail st (n+1) s t := by
  have go : ¬exit pc := by unfold Site at bounds; unfold exit; omega
  refine ⟨⟨by rw [here]; exact bounds,?_⟩,_,?_,rest⟩
  · intro op' k h
    rw [here,site] at h
    cases h
    exact data
  · unfold step
    rw [here,ite_eq_right go,site]
    exact ite_eq_left ok

/-- Polls may alter AL, DX and flags. ECX is the live epilogue result. -/
def At (st : Status) (n : Nat) (c : Core) (pc i cx : Nat) (b : Core) (target j u : Nat) : Prop :=
  ∀ ax dx z f, ∃ a e g h, Trail st n (point c pc i ax cx dx z f) (point b target j a u e g h)

theorem At.join {c b v : Core} {p i x q j y r l w : Nat}
    (a : At st n c p i x b q j y) (e : At st k b q j y v r l w) :
    At st (n+k) c p i x v r l w := by
  intro ax dx z f
  obtain ⟨a₁,e₁,g₁,h₁,u⟩ := a ax dx z f
  obtain ⟨a₂,e₂,g₂,h₂,t⟩ := e a₁ e₁ g₁ h₁
  exact ⟨a₂,e₂,g₂,h₂,u.join t⟩

#print axioms run_add
#print axioms Trail.run
#print axioms Trail.join
#print axioms logStep
#print axioms At.join

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
