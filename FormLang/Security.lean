import FormLang.Interference

/-!
# Safety independent of cost, constant time, tenant work bounds, shared memory

* `post_indep_cost`: behaviour never depends on the cost model, so a wrong
  hardware constant can make a performance claim wrong but never the program unsafe.
* `ct_exec`: programs branching only on public state, built from operations
  whose cost and public effect depend only on public state, run in constant time.
* `TenantBound`: the extra work other tenants can force on a program is bounded.
* `Share`: footprint split into owned bytes and shared regions; shared regions
  are counted once however many components reference them.
-/

namespace FormLang
variable {R : Type} {Op St : Type}

/-! ## Safety never depends on the cost model -/

theorem post_indep_cost {step step' : Op → St → St × Cost R}
    (h : ∀ o s, (step o s).1 = (step' o s).1) :
    ∀ P s, (exec step P s).1 = (exec step' P s).1 := by
  have hseq : ∀ {f f' g g' : St → St × Cost R}, (∀ s, (f s).1 = (f' s).1) →
      (∀ s, (g s).1 = (g' s).1) → ∀ s, (seqC f g s).1 = (seqC f' g' s).1 := by
    intro f f' g g' hf hg s; simp only [seqC]; rw [hf s, hg]
  have hiter : ∀ {f f' : St → St × Cost R}, (∀ s, (f s).1 = (f' s).1) →
      ∀ n s, (iterC f n s).1 = (iterC f' n s).1 := by
    intro f f' hf n
    induction n with
    | zero => intro _; rfl
    | succ n ih => exact hseq hf ih
  intro P
  induction P with
  | op o => exact h o
  | skip => intro _; rfl
  | seq p q hp hq => exact hseq hp hq
  | ite c p q hp hq => intro s; simp only [exec]; cases c s; exact hq s; exact hp s
  | rep n p hp => exact hiter hp n

/-- Any correctness property proven under one cost model holds under every other
cost model with the same behaviour. -/
theorem safety_transfer {step step' : Op → St → St × Cost R}
    (h : ∀ o s, (step o s).1 = (step' o s).1) {Safe : St → St → Prop} {P : Prog Op St}
    (hs : ∀ s, Safe s (exec step P s).1) : ∀ s, Safe s (exec step' P s).1 :=
  fun s => post_indep_cost h P s ▸ hs s

/-! ## Constant time -/

section CT
variable {Pub : Type} (low : St → Pub)

/-- Programs whose branch conditions read only public state. -/
def PublicBranches : Prog Op St → Prop
  | .op _ => True
  | .skip => True
  | .seq p q => PublicBranches p ∧ PublicBranches q
  | .ite c p q => (∀ s s', low s = low s' → c s = c s') ∧ PublicBranches p ∧ PublicBranches q
  | .rep _ p => PublicBranches p

/-- `f` is constant time: low-equivalent inputs give low-equivalent outputs at equal cost. -/
def CT (f : St → St × Cost R) : Prop :=
  ∀ s s', low s = low s' → low (f s).1 = low (f s').1 ∧ (f s).2 = (f s').2

variable {low}

theorem ct_seq {f g : St → St × Cost R} (hf : CT low f) (hg : CT low g) : CT low (seqC f g) := by
  intro s s' h
  obtain ⟨a1, a2⟩ := hf s s' h
  obtain ⟨b1, b2⟩ := hg _ _ a1
  exact ⟨b1, by simp only [seqC]; rw [a2, b2]⟩

theorem ct_iter {f : St → St × Cost R} (hf : CT low f) : ∀ n, CT low (iterC f n)
  | 0 => fun _ _ h => ⟨h, rfl⟩
  | n + 1 => ct_seq hf (ct_iter hf n)

/-- **Constant time.** Cost never depends on secrets. -/
theorem ct_exec {step : Op → St → St × Cost R} (hop : ∀ o, CT low (step o)) :
    ∀ P, PublicBranches low P → CT low (exec step P) := by
  intro P
  induction P with
  | op o => intro _; exact hop o
  | skip => intro _ s s' h; exact ⟨h, rfl⟩
  | seq p q hp hq => intro ⟨h1, h2⟩; exact ct_seq (hp h1) (hq h2)
  | ite c p q hp hq =>
    intro ⟨hc, h1, h2⟩ s s' h
    simp only [exec]; rw [hc s s' h]
    cases c s'
    · exact hq h2 s s' h
    · exact hp h1 s s' h
  | rep n p hp => intro h; exact ct_iter (hp h) n

end CT

/-! ## Tenant work bounds -/

section Tenant
variable {E : Type} (J : IfaceE R E)

/-- Whatever other tenants do (any interference stream), they force at most `k`
extra work on `P` beyond its isolated baseline `base`. -/
def TenantBound (P : Prog J.Op (J.St × Nat)) (base k : J.St → Cost R) : Prop :=
  ∀ ι s, cost (J.under ι) P (s, 0) ≤ base s + k s

/-- Isolation means no tenant can force any work at all. -/
theorem tenantBound_isolated (h : Isolated J) (ι0 : Nat → E) (P : Prog J.Op (J.St × Nat)) :
    TenantBound J P (fun s => cost (J.under ι0) P (s, 0)) (fun _ => 0) := by
  intro ι s; rw [Cost.add_zero, isolated_cost J h ι ι0]; exact Cost.le_refl _

end Tenant

/-! ## Owned versus shared memory -/

/-- Footprint: owned bytes plus, for each shared region, how many bytes are referenced. -/
structure Share (Reg : Type) where
  owned : Nat
  shared : Reg → Nat

namespace Share
variable {Reg : Type}

/-- Two components together: owned bytes add, shared regions are counted once. -/
def combine (a b : Share Reg) : Share Reg := ⟨a.owned + b.owned, fun r => max (a.shared r) (b.shared r)⟩

def sumOver (f : Reg → Nat) : List Reg → Nat
  | [] => 0
  | r :: rs => f r + sumOver f rs

/-- Total bytes held, over the region universe `rs`. -/
def total (a : Share Reg) (rs : List Reg) : Nat := a.owned + sumOver a.shared rs

/-- **Never double counted**: sharing the same regions twice adds nothing. -/
theorem combine_shared_idem {rs : List Reg} (a b : Share Reg) (h : b.shared = a.shared) :
    total (combine a b) rs = a.owned + b.owned + sumOver a.shared rs := by
  simp only [total, combine, h, Nat.max_self]

theorem sumOver_max_le (f g : Reg → Nat) :
    ∀ rs, sumOver (fun r => max (f r) (g r)) rs ≤ sumOver f rs + sumOver g rs
  | [] => Nat.le_refl _
  | r :: rs => by
    have := sumOver_max_le f g rs
    simp only [sumOver]
    have : max (f r) (g r) ≤ f r + g r := by omega
    omega

/-- Combined footprint never exceeds the sum of the parts. -/
theorem total_combine_le (a b : Share Reg) (rs : List Reg) :
    total (combine a b) rs ≤ total a rs + total b rs := by
  have := sumOver_max_le a.shared b.shared rs
  simp only [total, combine]; omega

end Share
end FormLang
