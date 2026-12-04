import FormLang.Gap
import FormLang.Ledger

/-!
# Instance optimality, Pareto optimality, design classes, conditional optimality

* `InstanceOptimal`: on *each* start state, within a stated per-instance gap of
  the best any correct program does on that same state.
* `Pareto`: where resources trade off, no correct program is no worse on every
  resource and strictly better on one.
* `OptimalIn`: optimality within a stated design class.
* `conditionalOptimal`: optimality resting on a named conjecture, as a ledgered claim.
-/

namespace FormLang
variable {R : Type}

def InstanceOptimal (I : Iface R) (spec : I.St → I.St → Prop) (P : Prog I.Op I.St)
    (gap : I.St → Cost R) : Prop :=
  Meets I spec P ∧ ∀ Q, Meets I spec Q → ∀ s, cost I P s ≤ cost I Q s + gap s

theorem InstanceOptimal.of_optimal {I : Iface R} {spec : I.St → I.St → Prop}
    {P : Prog I.Op I.St} (h : Optimal I spec P) : InstanceOptimal I spec P (fun _ => 0) :=
  ⟨h.1, fun Q hQ s => by rw [Cost.add_zero]; exact h.2 Q hQ s⟩

theorem InstanceOptimal.to_optimal {I : Iface R} {spec : I.St → I.St → Prop}
    {P : Prog I.Op I.St} (h : InstanceOptimal I spec P (fun _ => 0)) : Optimal I spec P :=
  ⟨h.1, fun Q hQ s => by have := h.2 Q hQ s; rwa [Cost.add_zero] at this⟩

/-- A lower bound plus a measured gap gives instance optimality. -/
theorem InstanceOptimal.of_gap {I : Iface R} {spec : I.St → I.St → Prop} {P : Prog I.Op I.St}
    {lb gap : I.St → Cost R} (hP : Meets I spec P) (hlb : LowerBound I spec lb)
    (hg : WithinGap I P lb gap) : InstanceOptimal I spec P gap :=
  ⟨hP, gap_vs_any hlb hg⟩

/-- `a` strictly dominates `b`: no worse anywhere, strictly better somewhere. -/
def Dominates (a b : Cost R) : Prop := a ≤ b ∧ ∃ r, a.get r < b.get r

def Pareto (I : Iface R) (spec : I.St → I.St → Prop) (P : Prog I.Op I.St) : Prop :=
  Meets I spec P ∧ ∀ Q, Meets I spec Q → ∀ s, ¬ Dominates (cost I Q s) (cost I P s)

theorem Pareto.of_optimal {I : Iface R} {spec : I.St → I.St → Prop} {P : Prog I.Op I.St}
    (h : Optimal I spec P) : Pareto I spec P :=
  ⟨h.1, fun Q hQ s ⟨_, r, hr⟩ => by have := h.2 Q hQ s r; omega⟩

/-- **Pareto optimality transfers down** through cost-complete layers. -/
theorem Impl.pareto_transfer {I L : Iface R} (A : Impl I L) (hc : A.Complete)
    {spec : I.St → I.St → Prop} {P : Prog I.Op I.St} (hP : Pareto I spec P) :
    Pareto L (A.pull spec) (A.compile P) := by
  refine ⟨fun t => ?_, fun Q hQ t ⟨hle, r, hr⟩ => ?_⟩
  · show spec (A.abs t) (A.abs (post L (A.compile P) t))
    rw [A.post_compile]; exact hP.1 _
  · obtain ⟨Q', hQ'⟩ := hc.2 Q
    have meets : Meets I spec Q' := by
      intro s
      obtain ⟨t0, rfl⟩ := hc.1 s
      have h := hQ t0
      simp only [Impl.pull] at h
      rw [(hQ' t0).1] at h
      exact h
    rw [A.cost_compile] at hle hr
    apply hP.2 Q' meets (A.abs t)
    exact ⟨Cost.le_trans (hQ' t).2 hle, r, Nat.lt_of_le_of_lt ((hQ' t).2 r) hr⟩

/-- Optimal within a design class `C` (a predicate on programs). -/
def OptimalIn (I : Iface R) (C : Prog I.Op I.St → Prop) (spec : I.St → I.St → Prop)
    (P : Prog I.Op I.St) : Prop :=
  C P ∧ Meets I spec P ∧ ∀ Q, C Q → Meets I spec Q → ∀ s, cost I P s ≤ cost I Q s

theorem OptimalIn.of_optimal {I : Iface R} {C : Prog I.Op I.St → Prop}
    {spec : I.St → I.St → Prop} {P : Prog I.Op I.St} (hC : C P) (h : Optimal I spec P) :
    OptimalIn I C spec P := ⟨hC, h.1, fun Q _ hQ => h.2 Q hQ⟩

/-- Optimal within the universal class is optimal. -/
theorem OptimalIn.univ {I : Iface R} {spec : I.St → I.St → Prop} {P : Prog I.Op I.St}
    (h : OptimalIn I (fun _ => True) spec P) : Optimal I spec P :=
  ⟨h.2.1, fun Q hQ => h.2.2 Q trivial hQ⟩

/-- Optimality conditional on a named conjecture: if the conjecture yields a
lower bound that `P` meets, `P` is optimal, recorded as a ledgered claim. -/
def conditionalOptimal (I : Iface R) (spec : I.St → I.St → Prop) (P : Prog I.Op I.St)
    (name : String) (conj : Prop) (lb : I.St → Cost R)
    (hbound : conj → LowerBound I spec lb) (hP : Meets I spec P)
    (hg : WithinGap I P lb (fun _ => 0)) : Claim where
  ledger := [⟨name, conj⟩]
  concl := Optimal I spec P
  proof h := optimal_of_gap_zero (hbound (h _ (List.mem_singleton.mpr rfl))) hP hg

end FormLang
