import FormLang.Stage2.LogicFormulaGuestRoot

/-!
# Induction pass reentry

The reset jumps use the same token memory. We prove that repeated runs
read the same source AST using determinism of `LogicSource.statement`,
not by assuming that reparse is successful or that node pointers match.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics
open LogicSource (Tokens Formula statement_iff)
open LogicLedger (Statement)

/-- The part of `Frame` preserved even across mode increments and saves
into 5005 and 5006. This includes all tactic words preceding the rows. -/
structure Across (s t : St) (f g : Table) : Prop where
  grow : Extends f g
  variableId : t.regs R.variableId = s.regs R.variableId
  indices : t.regs R.indices = s.regs R.indices
  first : t.mem 5002 = s.mem 5002
  script : ∀ i, 1048576 ≤ i → i < s.mem 5002 + 524288 → t.mem i = s.mem i
  tokens : ∀ i, 2600000 ≤ i → i < 3000000 → t.mem i = s.mem i

variable {addr : Names} {d : Pass} {xs : List Raw} {ts : Tokens} {s t u : St}
  {f g h : Table} {x : Statement}

theorem Frame.across (fr : Frame s t f g) : Across s t f g :=
  ⟨fr.grow,fr.variableId,fr.indices,fr.first,fr.script,fr.tokens⟩

theorem Across.trans (st : Across s t f g) (tu : Across t u g h) : Across s u f h :=
  ⟨Extends.trans (f := f) (g := g) (h := h) st.grow tu.grow,
    tu.variableId.trans st.variableId,tu.indices.trans st.indices,tu.first.trans st.first,
    fun i lo hi => (tu.script i lo (by rwa [st.first])).trans (st.script i lo hi),
    fun i lo hi => (tu.tokens i lo hi).trans (st.tokens i lo hi)⟩

def Pass.next (d : Pass) : Pass := {d with mode := d.mode + 1}

abbrev restart (s : St) :=
  setReg (store s (5005 + s.regs R.mode) (s.regs R.node)) R.mode (s.regs R.mode + 1)

private theorem restart_run (r : Rooted addr d xs s f x) (nz : d.v ≠ 0) (more : d.mode < 2) :
    Run B.root s B.read_formula (restart s) := by
  have sel : s.regs R.variableId ≠ 0 := by rwa [r.variableId]
  have again : s.regs R.mode ≠ 2 := r.mode.symm ▸ Nat.ne_of_lt more
  exact .no (decide_eq_false (fun ne => ne r.endTok)) (.no (decide_eq_false sel)
    (.no (decide_eq_false (r.found sel)) (.no (decide_eq_false again)
      (.store (.assign (.jump .refl))))))

private theorem restart_frame (more : s.regs R.mode < 2) : Across s (restart s) f f :=
  ⟨fun _ => rfl,rfl,rfl,ite_eq_right (by omega),fun _ _ _ => ite_eq_right (by omega),
    fun _ _ _ => ite_eq_right (by omega)⟩

private theorem Rooted.reentry (r : Rooted addr d xs s f x) (more : d.mode < 2) :
    Start addr d.next xs (Climb.restart s) f := by
  have hi : s.regs R.mode < 2 := by rwa [r.mode]
  refine ⟨?_,r.binders,?_,congrArg (·+1) r.mode,r.variableId,
    r.tape.frame (restart_frame (f := f) hi).tokens⟩
  · exact (r.ready.store _ _ (by unfold Local; omega)).set _ _ (by decide)
  · have sel := r.directive
    change Directive addr _ d.pick
    generalize d.pick = pick at sel ⊢
    cases pick <;> exact sel

theorem Rooted.replay (r : Rooted addr d xs s f x) (C : Context addr)
    (strict : xs = ts.map Raw.good) (parsed : Formula 129 .outer .loose ts x [])
    (nz : d.v ≠ 0) (more : d.mode < 2) (ok : ¬Rejected B.root s) :
    ∃ t g, Run B.root s B.root t ∧ Across s t f g ∧ Rooted addr d.next xs t g x ∧
      t.mem (5005+d.mode) = s.regs R.node ∧ (d.mode = 1 → t.mem 5005 = s.mem 5005) := by
  have pre := restart_run r nz more
  obtain ⟨t,g,ts',y,run,fr,good,claim,_,post⟩ := one_pass C (r.reentry more) (noReject ok pre)
  have same := (List.map_inj_right (f := Raw.good) fun _ _ => Raw.good.inj).mp
    (strict.symm.trans good)
  subst ts'
  have eq := Option.some.inj ((statement_iff.mpr parsed).symm.trans (statement_iff.mpr claim))
  subst y
  have hi : s.regs R.mode < 2 := by rwa [r.mode]
  refine ⟨t,g,pre.trans run,(restart_frame hi).trans fr.across,post,?_,?_⟩
  · have save : (restart s).mem (5005+d.mode) = s.regs R.node :=
      ite_eq_left (congrArg (5005+·) r.mode.symm)
    have slot : d.mode = 0 ∨ d.mode = 1 := by omega
    rcases slot with e | e <;> rw [e] at save ⊢
    · exact fr.orig.trans save
    · exact fr.nil.trans save
  · intro one
    exact fr.orig.trans (ite_eq_right (by have := r.mode; omega))

end FormLang.Stage2.LogicParserGuest.Climb
