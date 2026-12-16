import FormLang.Stage2.LogicRadixGuestWalk

/-! Execute `intern` and the leaf comparison. A hit goes directly to
`result`; a collision executes the second descent and provides the precise
incoming link and old subtree pointer at `fork`. -/
namespace FormLang.Stage2.LogicParserGuest.Radix

abbrev rootWord (s : St) := 5000000 + s.regs R.a

structure ForkAt (s t : St) (l i c : Nat) : Prop extends Intact s t where
  slot : t.regs R.slot = l
  node : t.regs R.node = s.mem l
  input : t.regs R.key = key s
  bit : t.regs R.bit = 5010+i
  name : t.regs R.name = c

variable {s t : St} {addr : Names} {f : Table} {owner : RAM} {j y l i c : Nat}

private def eight (b tag : Nat) :=
  let d := b+b
  let q := d+d
  q+q+tag

private theorem eight_eq (b tag : Nat) : eight b tag = 8*b+tag := by dsimp [eight]; omega

private def start (s : St) :=
  let b := s.regs R.b
  let t := setReg s R.key (b+b)
  let t := setReg t R.key (b+b+(b+b))
  let t := setReg t R.key (eight b (s.regs R.tag))
  setReg (setReg t R.bit 0) R.slot (rootWord s)

private theorem start_run (s : St) : Run B.intern s B.descend (start s) :=
  .assign (.assign (.assign (.assign (.label (.assign (.label .refl))))))

private theorem start_ok (s : St) : Intact s (start s) := by
  unfold start
  repeat' apply Intact.set _ _ _ (by decide)
  exact .refl

private def readKey (s : St) :=
  let n := s.regs R.node
  let b := s.mem (n+524290)
  let t := setReg s R.ch b
  let t := setReg t R.ch (b+b)
  let t := setReg t R.ch (b+b+(b+b))
  setReg t R.ch (eight b (s.mem (n+524288)))

private theorem read_ok (s : St) : Intact s (readKey s) := by
  unfold readKey
  repeat' apply Intact.set _ _ _ (by decide)
  exact .refl

private theorem first (walk : Scan s.mem (key s) 0 (rootWord s) j) :
    ∃ t, Run B.intern s B.leaf t ∧ Intact s t ∧ t.regs R.slot = j ∧
      t.regs R.node = s.mem j ∧ t.regs R.key = key s ∧ t.regs R.bit = 0 := by
  obtain ⟨t,path,post,slot,node,input,bit,_⟩ := walk.run (s := start s) rfl rfl (eight_eq _ _) rfl
  exact ⟨t,(start_run s).trans path,(start_ok s).trans post,slot,node,input,bit⟩

theorem empty_run (empty : s.mem (rootWord s) = 0) :
    ∃ t, Run B.intern s B.allocate t ∧ Intact s t ∧ t.regs R.slot = rootWord s := by
  obtain ⟨t,path,post,slot,node,_,bit⟩ := first (s := s) (.stop (.inl (by rw [empty]; decide)))
  exact ⟨t,path.trans (.no (decide_eq_false (fun ne => ne bit))
    (.yes (decide_eq_true (node.trans empty)) .refl)),post,slot⟩

private theorem replay (pw : Powers s.mem) (diff : Diff (key s) y 24 0 i c)
    (walk : Scan s.mem (key s) (5010+i) (rootWord s) l) (st : Intact s t)
    (input : t.regs R.key = key s) (old : t.regs R.ch = y)
    (bit : t.regs R.bit = 5033) (q : t.regs R.q = 0) :
    ∃ u, Run B.differ t B.fork u ∧ ForkAt s u l i c := by
  obtain ⟨u,path,ok,keyEq,bitEq,name⟩ := diff.run (s := t) (by rwa [st.mem])
    (Nat.le_refl _) input old bit q
  let x := setReg u R.slot (5000000 + u.regs R.a)
  have reset : Run B.find u B.descend x := .assign (.label .refl)
  have keep : Intact s x := (st.trans ok).set _ _ (by decide)
  have slot : x.regs R.slot = rootWord s := by
    change 5000000 + u.regs R.a = _; rw [(st.trans ok).regs R.a (by decide)]
  obtain ⟨v,tail,post,sl,node,k,b,n⟩ := walk.run keep.mem slot keyEq bitEq
  rw [ite_eq_right (show 5010+i ≠ 0 by omega)] at tail
  exact ⟨v,path.trans (reset.trans tail),keep.trans post,sl,node,k,b,n.trans name⟩

private theorem hit (bit : s.regs R.bit = 0) (nz : s.regs R.node ≠ 0)
    (eq : s.regs R.key = (readKey s).regs R.ch) : Run B.leaf s B.result (readKey s) :=
  .no (decide_eq_false (fun ne => ne bit)) (.no (decide_eq_false nz)
    (.assign (.assign (.assign (.assign (.yes (decide_eq_true eq) .refl))))))

private abbrev collide (s : St) := setReg (setReg (readKey s) R.bit 5033) R.q 0

private theorem miss (bit : s.regs R.bit = 0) (nz : s.regs R.node ≠ 0)
    (ne : s.regs R.key ≠ (readKey s).regs R.ch) : Run B.leaf s B.differ (collide s) :=
  .no (decide_eq_false (fun ne => ne bit)) (.no (decide_eq_false nz)
    (.assign (.assign (.assign (.assign (.no (decide_eq_false ne)
      (.assign (.assign (.label .refl)))))))))

private theorem read_eq {a p : Nat} (it : Item s a y p) (st : Intact s t)
    (node : t.regs R.node = p) : (readKey t).regs R.ch = y := by
  change eight (t.mem (t.regs R.node+524290)) (t.mem (t.regs R.node+524288)) = _
  rw [eight_eq,st.mem,node]; exact it.key

private theorem hit_run (path : Run B.intern s B.leaf t) (st : Intact s t)
    (ptr : f (s.regs R.a) (key s) = t.regs R.node) (nz : t.regs R.node ≠ 0)
    (bit : t.regs R.bit = 0) (eq : t.regs R.key = (readKey t).regs R.ch) :
    ∃ u, Run B.intern s B.result u ∧ Intact s u ∧ f (s.regs R.a) (key s) = u.regs R.node ∧
      u.regs R.node ≠ 0 :=
  ⟨readKey t,path.trans (hit bit nz eq),st.trans (read_ok t),ptr,nz⟩

private theorem restart (pw : Powers s.mem) (st : Intact s t)
    (input : t.regs R.key = key s) (old : t.regs R.ch = y) (diff : Diff (key s) y 24 0 i c)
    (walk : Scan s.mem (key s) (5010+i) (rootWord s) l) :
    ∃ u, Run B.differ (setReg (setReg t R.bit 5033) R.q 0) B.fork u ∧ ForkAt s u l i c := by
  have keep := (st.set R.bit 5033 (by decide)).set R.q 0 (by decide)
  exact replay pw diff walk keep input old rfl rfl

private theorem miss_run (pw : Powers s.mem) (path : Run B.intern s B.leaf t) (st : Intact s t)
    (nz : t.regs R.node ≠ 0) (bit : t.regs R.bit = 0) (input : t.regs R.key = key s)
    (old : (readKey t).regs R.ch = y) (ne : key s ≠ y) (diff : Diff (key s) y 24 0 i c)
    (walk : Scan s.mem (key s) (5010+i) (rootWord s) l) :
    ∃ u, Run B.intern s B.fork u ∧ ForkAt s u l i c := by
  have test : t.regs R.key ≠ (readKey t).regs R.ch := fun eq => ne (input.symm.trans (eq.trans old))
  obtain ⟨u,tail,post⟩ := restart pw (st.trans (read_ok t)) input old diff walk
  exact ⟨u,path.trans ((miss bit nz test).trans tail),post⟩

/-- The second disjunct carries a proved edit, not a condition that the
subsequent stores somehow produce a correct tree. -/
theorem lookup (inv : Inv addr s f)
    (search : Search s.mem owner (s.regs R.heap) (s.regs R.a) (f (s.regs R.a))
      (key s) 24 0 (rootWord s)) :
    (∃ t, Run B.intern s B.result t ∧ Intact s t ∧ f (s.regs R.a) (key s) = t.regs R.node ∧
      t.regs R.node ≠ 0) ∨
    (f (s.regs R.a) (key s) = 0 ∧ ∃ t l i c, Run B.intern s B.fork t ∧ ForkAt s t l i c ∧
      Edit s.mem owner (s.regs R.heap) (s.regs R.a) (f (s.regs R.a))
        (key s) 24 0 (rootWord s) l i c) := by
  obtain ⟨j,y,scan,_,found,pos,_,decision⟩ := search
  obtain ⟨t,path,st,_,node,input,bit⟩ := first scan
  have nz : t.regs R.node ≠ 0 := by rw [node]; exact Nat.ne_of_gt pos
  have live : f (s.regs R.a) y ≠ 0 := by rw [found]; exact Nat.ne_of_gt pos
  have old := read_eq (inv.rows live).2 st (node.trans found.symm)
  rcases decision with eq | ⟨empty,l,i,c,diff,walk,edit⟩
  · exact .inl (hit_run path st ((congrArg (f _) eq).trans (found.trans node.symm)) nz bit
      (input.trans (eq.trans old.symm)))
  · obtain ⟨u,tail,post⟩ := miss_run inv.powers path st nz bit input old
      (fun eq => live (eq ▸ empty)) diff walk
    exact .inr ⟨empty,u,l,i,c,tail,post,edit⟩

end FormLang.Stage2.LogicParserGuest.Radix
