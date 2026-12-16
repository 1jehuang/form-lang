import FormLang.Architecture.ServiceResidentPrimeDecode
import FormLang.Architecture.ServiceResidentPrimeStep
import FormLang.Architecture.ServiceResidentPrimePreserve

/-! Execute the initialization slice from the current RAM before **each**
step. The endpoint is the first port-loop window, not a CPU halt. Neither
write confinement nor intact code is enforced by the runner. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

def step (s : S) : Option S := do
  if s.pc = 0x11e1e2 then none else
    let (op,k) ← fetch (image s.mem) s.pc
    return act op k s

def run : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do run n (← step s)

def Safe (s : S) : Op → Prop
  | .call => sub s.sp 8 = 0x11b018
  | .first => Allowed s.ax
  | .second => Allowed (sub s.ax 8)
  | .cursor => Allowed 0x6001e0
  | .store => Allowed (sub s.dx 32)
  | _ => True

inductive Path : S → S → Nat → Prop where
  | refl (s) : Path s s 0
  | fire {s t op k n} : s.pc ≠ 0x11e1e2 →
      (∀ {m}, Text m → fetch m s.pc = some (op,k)) → Safe s op →
      Path (act op k s) t n → Path s t (n+1)

variable {s t u : S} {n k : Nat}

theorem Safe.keeps {op} (h : Safe s op) (k : Nat) : Keeps s.mem (act op k s).mem := by
  cases op with
  | call => exact Keeps.store _ (.inl h) _
  | first | second | store | cursor => exact Keeps.store _ h _
  | _ => exact Keeps.refl _

theorem Path.trans (l : Path s t n) (r : Path t u k) : Path s u (n+k) := by
  induction l with
  | refl => simpa using r
  | fire a b c _ ih => rw [Nat.add_right_comm]; exact .fire a b c (ih r)

theorem Path.run_eq (p : Path s t n) (h : Text (image s.mem)) : run n s = some t := by
  induction p with
  | refl => rfl
  | @fire s t op k n a b c _ ih =>
    rw [run,step,ite_eq_right a,b h]
    exact ih ((c.keeps k).text h)

theorem run_add (n k : Nat) (s : S) : run (n+k) s = (run n s).bind (run k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,run]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step s with
    | none => rfl
    | some t => exact ih t

#print axioms Safe.keeps
#print axioms Path.trans
#print axioms Path.run_eq
#print axioms run_add
end FormLang.Architecture.ServiceResidentWitnessElf.Prime
