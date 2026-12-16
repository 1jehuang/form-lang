import FormLang.Stage2.LogicFormulaGuestCore

/-! The interner call/return ABI of `logic_source.form`. The branch chain is
checked against the same resolved commands as its callers. Local writes to
the two-word parser stack or pass scratch cannot disturb the trie or rows. -/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics

variable {addr : Names} {s t u : St} {f g h : Table}

theorem Ready.frame (ready : Ready addr s f) (n : t.regs R.n = s.regs R.n)
    (idx : t.regs R.indices = s.regs R.indices) (out : t.regs R.out = s.regs R.out)
    (heap : t.regs R.heap = s.regs R.heap) (same : ∀ i, ¬ Local i → t.mem i = s.mem i) :
    Ready addr t f := by
  refine ⟨ready.inv.frame n idx out heap same, fun {w} live => ?_⟩
  have := (ready.inv.names live).1
  exact (same _ (by unfold Local; omega)).trans (ready.key live)

theorem Ready.set (ready : Ready addr s f) (r : Fin 23) (v : Nat)
    (keep : r ≠ R.n ∧ r ≠ R.indices ∧ r ≠ R.out ∧ r ≠ R.heap) :
    Ready addr (setReg s r v) f := ⟨ready.inv.set r v keep, ready.key⟩

theorem Ready.store (ready : Ready addr s f) (i v : Nat) (place : Local i) :
    Ready addr (store s i v) f :=
  ready.frame rfl rfl rfl rfl fun j outside =>
    ite_eq_right (show j ≠ i from fun eq => outside (eq.symm ▸ place))

theorem Frame.refl : Frame s s f f :=
  ⟨fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem Frame.trans (st : Frame s t f g) (tu : Frame t u g h) : Frame s u f h :=
  ⟨Extends.trans (f := f) (g := g) (h := h) st.grow tu.grow,tu.mode.trans st.mode,
    tu.variableId.trans st.variableId,
    tu.indices.trans st.indices,tu.first.trans st.first,tu.orig.trans st.orig,tu.nil.trans st.nil,
    fun i lo hi => (tu.script i lo (by rwa [st.first])).trans (st.script i lo hi),
    fun i lo hi => (tu.tokens i lo hi).trans (st.tokens i lo hi)⟩

theorem Frame.same (mode : t.regs R.mode = s.regs R.mode)
    (var : t.regs R.variableId = s.regs R.variableId) (idx : t.regs R.indices = s.regs R.indices)
    (mem : t.mem = s.mem) : Frame s t f f :=
  ⟨fun _ => rfl,mode,var,idx,congrFun mem _,congrFun mem _,congrFun mem _,
    fun i _ _ => congrFun mem i,fun i _ _ => congrFun mem i⟩

theorem Frame.write (i v : Nat) (place : i = 5004 ∨ 6000 ≤ i ∧ i ≤ 6259) :
    Frame s (store s i v) f f := by
  have same (j : Nat) (ne : j ≠ i) : (store s i v).mem j = s.mem j := ite_eq_right ne
  exact ⟨fun _ => rfl,rfl,rfl,rfl,same _ (by omega),same _ (by omega),same _ (by omega),
    fun j _ _ => same j (by omega), fun j _ _ => same j (by omega)⟩

theorem Frame.directive (fr : Frame s t f g) {pick} (d : Directive addr s pick) :
    Directive addr t pick := by cases pick <;> simp only [Directive, fr.variableId] <;> exact d

theorem returned_frame (ready : Ready addr s f) (ret : Returns s t f g) : Frame s t f g := by
  refine ⟨ret.extendsTable,ret.regs _ (by decide),ret.regs _ (by decide),
    ret.regs _ (by decide),ret.first,ret.frame _ (by decide) (.inl (by omega)),
    ret.frame _ (by decide) (.inl (by omega)),?_,?_⟩
  · have := ready.inv.layout.bounds
    exact fun j lo hi => ret.frame j (by omega) (.inl (by omega))
  · exact fun j lo hi => ret.frame j (by omega) (.inr (by omega))

theorem returned_saved (ret : Returns s t f g) (i : Nat) (lo : 5004 ≤ i) (hi : i ≤ 6259) :
    t.mem i = s.mem i := ret.frame _ (by omega) (.inl (by omega))

theorem returned_hit (ret : Returns s t f g) :
    Hit g (s.regs R.tag) (s.regs R.a) (s.regs R.b) (t.regs R.node) := ⟨ret.found,ret.live⟩

theorem returned_other (ret : Returns s t f g) (small : s.regs R.tag ≤ 5)
    (other : s.regs R.tag ≠ 3) (a b : Nat) : g a (8*b + 3) = f a (8*b + 3) := by
  rcases ret.outcome with old | fresh
  · rw [old.1]
  have ne : 8*b + 3 ≠ Radix.key s := by unfold Radix.key; omega
  rw [fresh.update, enter]
  split
  · subst a; exact ite_eq_right ne
  · rfl

theorem returned_ready (C : Context addr) (ready : Ready addr s f) (inv : Inv addr t g)
    (ret : Returns s t f g) : Ready addr t g := by
  refine ⟨inv,fun {w} live => ?_⟩
  have := C.dict.bounds live
  exact (ret.frame _ (by omega) (.inr (by omega))).trans (ready.key live)

/-- The last arm falls through to `parsed` (the second induction join
uses code 7). This is the *whole* branch chain, even for unused codes. -/
def resume (r : Nat) : Cursor :=
  if r = 0 then B.suffix else if r = 1 then B.atom_done else if r = 2 then B.pair_done
  else if r = 3 then B.unit_done else if r = 4 then B.ledger_done else if r = 5 then B.head_done
  else if r = 6 then B.step_done else B.parsed

private theorem arm {k : Fin (2^64)} {l : Label} {p q : Cursor} (tail : Run p s q s) :
    Run (.branch ⟨.reg R.ret, .eq, .lit k⟩ l.bytes :: p) s
      (if s.regs R.ret = k.val then l.cursor else q) s := by
  split
  · rename_i hit; exact .yes (decide_eq_true hit) .refl
  · rename_i miss; exact .no (decide_eq_false miss) tail

theorem result_run (s : St) : Run B.result s (resume (s.regs R.ret)) s :=
  arm (arm (arm (arm (arm (arm (arm (.label .refl)))))))

theorem connective_run (s : St) : Run B.connective s B.intern (setReg s R.ret 0) :=
  .assign (.jump .refl)

theorem Context.call (C : Context addr) (ready : Ready addr s f)
    (root : Root addr s (s.regs R.a)) (tag : s.regs R.tag ≤ 5) (b : s.regs R.b < 1943216)
    {r : Nat} (ret : s.regs R.ret = r) (ok : ¬Rejected B.intern s) :
    ∃ t g, Run B.intern s (resume r) t ∧ Ready addr t g ∧ Returns s t f g := by
  obtain ⟨t,g,run,inv,out⟩ := (C.intern ready.inv root tag b).resolve_left ok
  have post := result_run t
  rw [out.regs _ (by decide), ret] at post
  exact ⟨t,g,run.trans post,returned_ready C ready inv out,out⟩

end FormLang.Stage2.LogicParserGuest.Climb
