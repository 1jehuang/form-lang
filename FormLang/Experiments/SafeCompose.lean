import FormLang.Experiments.SafeAsm

/-!
# Experiment: lifting `SafeMeets` to source statements

`SSafe P Q fp s`: from every `P`-state some `Eval` run of `s` exists, and every
run meets `Q` and frames `fp`. Rules for `seq`, `ifz`, `whilenz` (with a `Nat`
variant), and `asm` (equivalent to `SafeMeets`), a read-footprint judgment with
a counterexample, and zero-cost facts (rules do not change program text).

Not imported by production modules. Build with
`lake env lean FormLang/Experiments/SafeCompose.lean`.
-/

namespace FormLang.Experiments.SafeCompose
open FormLang FormLang.Isa FormLang.Experiments.SafeAsm

def SSafe (P : MSt → Prop) (Q : MSt → MSt → Prop) (fp : Nat → Prop) (s : Stmt) : Prop :=
  ∀ st, P st → (∃ st' c, Eval s st st' c) ∧
    ∀ st' c, Eval s st st' c → Q st st' ∧ Frame fp st st'

theorem Frame.trans {fp1 fp2 : Nat → Prop} {a b c : MSt} (h1 : Frame fp1 a b)
    (h2 : Frame fp2 b c) : Frame (fun x => fp1 x ∨ fp2 x) a c := fun x hx => by
  rw [h2 x (fun h => hx (.inr h)), h1 x (fun h => hx (.inl h))]

theorem Frame.mono {fp fp' : Nat → Prop} {a b : MSt} (h : Frame fp a b)
    (hs : ∀ x, fp x → fp' x) : Frame fp' a b := fun x hx => h x (fun h => hx (hs x h))

/-! ## (1) Sequencing -/

theorem ssafe_seq {P M Q fp1 fp2 s1 s2}
    (h1 : SSafe P M fp1 s1) (h2 : SSafe (fun st1 => ∃ st, P st ∧ M st st1) Q fp2 s2) :
    SSafe P (fun st st2 => ∃ st1, M st st1 ∧ Q st1 st2) (fun a => fp1 a ∨ fp2 a)
      (.seq s1 s2) := by
  intro st hP
  refine ⟨?_, ?_⟩
  · obtain ⟨st1, c1, e1⟩ := (h1 st hP).1
    have hM := ((h1 st hP).2 st1 c1 e1).1
    obtain ⟨st2, c2, e2⟩ := (h2 st1 ⟨st, hP, hM⟩).1
    exact ⟨st2, c1 + c2, .seq e1 e2⟩
  · intro st2 c e
    cases e with
    | seq e1 e2 =>
      obtain ⟨hM, hf1⟩ := (h1 st hP).2 _ _ e1
      obtain ⟨hQ, hf2⟩ := (h2 _ ⟨st, hP, hM⟩).2 _ _ e2
      exact ⟨⟨_, hM, hQ⟩, Frame.trans hf1 hf2⟩

/-- Cost of any seq run is the sum of the component runs' (unique) costs. -/
theorem seq_cost {s1 s2 st st1 st2 c1 c2 st' c} (e1 : Eval s1 st st1 c1)
    (e2 : Eval s2 st1 st2 c2) (e : Eval (.seq s1 s2) st st' c) : st' = st2 ∧ c = c1 + c2 :=
  Eval.det e (.seq e1 e2)

/-! ## (2) Conditional -/

theorem ssafe_ifz {P Q fp r s t}
    (hs : SSafe (fun st => P st ∧ st.regs r = 0) Q fp s)
    (ht : SSafe (fun st => P st ∧ st.regs r ≠ 0) Q fp t) :
    SSafe P Q fp (.ifz r s t) := by
  intro st hP
  by_cases hz : st.regs r = 0
  · refine ⟨?_, ?_⟩
    · obtain ⟨st', c, e⟩ := (hs st ⟨hP, hz⟩).1; exact ⟨st', _, .ifz_z hz e⟩
    · intro st' c e
      cases e with
      | ifz_z _ e => exact (hs st ⟨hP, hz⟩).2 _ _ e
      | ifz_nz h _ => exact absurd hz h
  · refine ⟨?_, ?_⟩
    · obtain ⟨st', c, e⟩ := (ht st ⟨hP, hz⟩).1; exact ⟨st', _, .ifz_nz hz e⟩
    · intro st' c e
      cases e with
      | ifz_z h _ => exact absurd h hz
      | ifz_nz _ e => exact (ht st ⟨hP, hz⟩).2 _ _ e

/-! ## (3) Loop with invariant `I` and variant `V` (termination) -/

theorem ssafe_while {I : MSt → Prop} {V : MSt → Nat} {fp r s}
    (hb : SSafe (fun st => I st ∧ st.regs r ≠ 0) (fun st st' => I st' ∧ V st' < V st) fp s) :
    SSafe I (fun _ st' => I st' ∧ st'.regs r = 0) fp (.whilenz r s) := by
  intro st hI
  refine ⟨?_, ?_⟩
  · -- termination by strong induction on the variant
    suffices ∀ n st, V st = n → I st → ∃ st' c, Eval (.whilenz r s) st st' c from this _ st rfl hI
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro st h hI
      by_cases hz : st.regs r = 0
      · exact ⟨st, _, .w_z hz⟩
      · obtain ⟨st1, c1, e1⟩ := (hb st ⟨hI, hz⟩).1
        obtain ⟨hI1, hV⟩ := ((hb st ⟨hI, hz⟩).2 _ _ e1).1
        obtain ⟨st2, c2, e2⟩ := ih (V st1) (h ▸ hV) st1 rfl hI1
        exact ⟨st2, _, .w_nz hz e1 e2⟩
  · intro st' c e
    generalize hw : Stmt.whilenz r s = w at e
    revert hI
    induction e with
    | w_z hz => intro hI; cases hw; exact ⟨⟨hI, hz⟩, fun _ _ => rfl⟩
    | w_nz hz e1 _ _ ih2 =>
      intro hI; cases hw
      obtain ⟨⟨hI1, _⟩, hf1⟩ := (hb _ ⟨hI, hz⟩).2 _ _ e1
      obtain ⟨hQ, hf2⟩ := ih2 rfl hI1
      exact ⟨hQ, Frame.mono (Frame.trans hf1 hf2) (fun _ h => h.elim id id)⟩
    | _ => intros; cases hw

/-! ## (4) `asm` blocks: `SafeMeets` is exactly `SSafe` on `.asm D` -/

theorem ssafe_asm_iff {P Q fp} {D : List Instr} : SafeMeets P Q fp D ↔ SSafe P Q fp (.asm D) := by
  have hev : ∀ st st' c, Eval (.asm D) st st' c ↔ MRun D st st' c :=
    fun _ _ _ => ⟨fun | .asm h => h, fun h => .asm h⟩
  simp only [SafeMeets, SSafe, hev]

/-! ## (5) Read footprint -/

/-- Runs from `P`-states agreeing on registers and on memory in `rfp` end in
states agreeing on registers and `rfp`, with equal cost. -/
def ReadsWithin (P : MSt → Prop) (rfp : Nat → Prop) (s : Stmt) : Prop :=
  ∀ st1 st2, P st1 → P st2 → st1.regs = st2.regs → (∀ a, rfp a → st1.mem a = st2.mem a) →
    ∀ st1' st2' c1 c2, Eval s st1 st1' c1 → Eval s st2 st2' c2 →
      c1 = c2 ∧ st1'.regs = st2'.regs ∧ ∀ a, rfp a → st1'.mem a = st2'.mem a

/-- Positive: `li` reads nothing from memory. -/
theorem li_reads_nothing (rd n : Nat) :
    ReadsWithin (fun _ => True) (fun _ => False) (.basic (.li rd n)) := by
  intro st1 st2 _ _ hr _ _ _ _ _ e1 e2
  cases e1; cases e2
  exact ⟨rfl, by simp [execB, hr], fun _ h => h.elim⟩

/-- Counterexample: `ld 0 1` reads address `regs 1`, outside the empty `rfp`. -/
theorem ld_reads_outside :
    ¬ ReadsWithin (fun _ => True) (fun _ => False) (.basic (.ld 0 1)) := by
  intro h
  have := (h st0 ⟨fun _ => 0, fun a => if a = 0 then 1 else 0⟩ trivial trivial rfl
    (fun _ h => h.elim) _ _ _ _ .basic .basic).2.1
  have := congrFun this 0
  simp [execB, upd, st0] at this

/-! ## (6) Zero cost: rules conclude about the unchanged program text -/

theorem seq_zero_cost (s1 s2 : Stmt) : compile (.seq s1 s2) = compile s1 ++ compile s2 := rfl
theorem asm_zero_cost (D : List Instr) : compile (.asm D) = D := rfl

end FormLang.Experiments.SafeCompose

#print axioms FormLang.Experiments.SafeCompose.ssafe_seq
#print axioms FormLang.Experiments.SafeCompose.seq_cost
#print axioms FormLang.Experiments.SafeCompose.ssafe_ifz
#print axioms FormLang.Experiments.SafeCompose.ssafe_while
#print axioms FormLang.Experiments.SafeCompose.ssafe_asm_iff
#print axioms FormLang.Experiments.SafeCompose.li_reads_nothing
#print axioms FormLang.Experiments.SafeCompose.ld_reads_outside
