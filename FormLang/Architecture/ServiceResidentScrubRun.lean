import FormLang.Architecture.ServiceResidentScrubSites
import FormLang.Architecture.ServiceResidentScrubStep

/-! Execution uses the current store history both for instruction fetch and for
SCASQ. A path certificate records every fetch for any memory still carrying
the three linked windows. It is not supplied to the executable. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

abbrev Source := List Nat → Bytes

def step (code : Source) (rd : Reader) (s : S) : Option S := do
  let (op,len) ← fetch (code s.stores) s.pc
  act rd op len s

def run (code : Source) (rd : Reader) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do run code rd n (← step code rd s)

inductive Path (rd : Reader) : S → S → Nat → Prop where
  | refl (s : S) : Path rd s s 0
  | step {s u t op len k} : (∀ {m}, Text m → fetch m s.pc = some (op,len)) →
      act rd op len s = some u → Path rd u t k → Path rd s t (k+1)

variable {rd : Reader} {code : Source} {s t u : S} {n k : Nat}

theorem Path.trans (p : Path rd s t n) (q : Path rd t u k) : Path rd s u (n+k) := by
  induction p with
  | refl => simpa using q
  | step f a _ ih => rw [Nat.add_right_comm]; exact .step f a (ih q)

theorem Path.split (p : Path rd s t n) (i : Nat) (hi : i ≤ n) :
    ∃ v, Path rd s v i ∧ Path rd v t (n-i) := by
  induction i generalizing s n with
  | zero => exact ⟨s,.refl _,p⟩
  | succ i ih =>
    cases p with
    | refl => omega
    | step f a rest =>
      obtain ⟨v,l,r⟩ := ih rest (Nat.le_of_succ_le_succ hi)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨v,.step f a l,r⟩

theorem run_add (code : Source) (rd : Reader) (n k : Nat) (s : S) :
    run code rd (n+k) s = (run code rd n s).bind (run code rd k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,run]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step code rd s with
    | none => rfl
    | some t => exact ih t

#print axioms Path.trans
#print axioms Path.split
#print axioms run_add
end FormLang.Architecture.ServiceResidentWipe.Scrub
