import FormLang.Core

/-!
# Worst case, tail latency, and no performance cliffs

* `WorstBound`: a proven bound on every path from every state.
* Randomness and contention are a finite weighted distribution over start
  states (or random seeds threaded through state). `TailBound` states that the
  probability mass where resource `r` exceeds `b` is at most `ε` (out of the
  total weight). A p99 is `TailBound d r b (total/100)`.
* `Sensitive`: a small change in state changes cost by a bounded amount.
-/

namespace FormLang
variable {R : Type}

def WorstBound (I : Iface R) (P : Prog I.Op I.St) (b : Cost R) : Prop := ∀ s, cost I P s ≤ b

/-- Branches: the worst case of `ite` is covered by bounds on both arms. -/
theorem worst_ite {I : Iface R} {c : I.St → Bool} {p q : Prog I.Op I.St} {b : Cost R}
    (hp : WorstBound I p b) (hq : WorstBound I q b) : WorstBound I (.ite c p q) b := by
  intro s; show (exec I.step (.ite c p q) s).2 ≤ b
  simp only [exec]; cases c s
  · exact hq s
  · exact hp s

/-- Constant per-step bounds compose: `rep n p` costs at most `n` copies of `p`'s bound. -/
def nsmul (n : Nat) (b : Cost R) : Cost R := ⟨fun r => n * b.get r⟩

theorem worst_rep {I : Iface R} {p : Prog I.Op I.St} {b : Cost R} (hp : WorstBound I p b) :
    ∀ n, WorstBound I (.rep n p) (nsmul n b)
  | 0, _ => fun r => by simp [cost, exec, iterC, nsmul]
  | n + 1, s => fun r => by
    have h1 := hp s r
    have h2 := worst_rep hp n (post I p s) r
    rw [cost_rep_succ]; simp only [Cost.add_get, nsmul] at *
    rw [Nat.succ_mul]; omega

/-- A finite weighted distribution. -/
abbrev Dist (α : Type) := List (Nat × α)

def Dist.mass {α : Type} (d : Dist α) (E : α → Bool) : Nat :=
  (d.map fun x => if E x.2 then x.1 else 0).foldr (· + ·) 0

theorem Dist.mass_le {α : Type} (d : Dist α) {E F : α → Bool} (h : ∀ a, E a → F a) :
    d.mass E ≤ d.mass F := by
  induction d with
  | nil => exact Nat.le_refl _
  | cons x d ih =>
    simp only [Dist.mass, List.map, List.foldr] at *
    have hx := h x.2
    cases hE : E x.2 <;> cases hF : F x.2 <;> simp_all <;> omega

theorem Dist.mass_false {α : Type} (d : Dist α) : d.mass (fun _ => false) = 0 := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    simp only [Dist.mass, List.map, List.foldr, Bool.false_eq_true, ite_false] at *
    rw [ih]

/-- Tail bound: mass of states where `r` exceeds `b` is at most `ε`. -/
def TailBound (I : Iface R) (P : Prog I.Op I.St) (d : Dist I.St) (r : R) (b ε : Nat) : Prop :=
  d.mass (fun s => decide (b < (cost I P s).get r)) ≤ ε

/-- A worst-case bound gives a zero tail at that bound. -/
theorem tail_of_worst {I : Iface R} {P : Prog I.Op I.St} {b : Cost R} (h : WorstBound I P b)
    (d : Dist I.St) (r : R) : TailBound I P d r (b.get r) 0 := by
  unfold TailBound
  have := Dist.mass_le d (E := fun s => decide (b.get r < (cost I P s).get r))
    (F := fun _ => false) (fun s hs => by have := h s r; simp at hs; omega)
  rw [Dist.mass_false] at this; exact this

/-- Tails are monotone: a looser latency bound has no larger tail. -/
theorem tail_mono {I : Iface R} {P : Prog I.Op I.St} {d : Dist I.St} {r : R} {b b' ε : Nat}
    (hb : b ≤ b') (h : TailBound I P d r b ε) : TailBound I P d r b' ε :=
  Nat.le_trans (Dist.mass_le d (fun s hs => by simp at *; omega)) h

/-- No cliffs: cost on resource `r` changes by at most `K · dist s s'`. -/
def Sensitive (I : Iface R) (P : Prog I.Op I.St) (dist : I.St → I.St → Nat) (r : R) (K : Nat) :
    Prop := ∀ s s', (cost I P s).get r ≤ (cost I P s').get r + K * dist s s'

/-- State-independent cost has sensitivity zero. -/
theorem sensitive_const {I : Iface R} {P : Prog I.Op I.St} (dist : I.St → I.St → Nat) (r : R)
    (h : ∀ s s', cost I P s = cost I P s') : Sensitive I P dist r 0 :=
  fun s s' => by rw [h s s']; omega

theorem Sensitive.mono {I : Iface R} {P : Prog I.Op I.St} {dist : I.St → I.St → Nat} {r : R}
    {K K' : Nat} (hK : K ≤ K') (h : Sensitive I P dist r K) : Sensitive I P dist r K' :=
  fun s s' => Nat.le_trans (h s s') (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK) _)

end FormLang
