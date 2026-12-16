import FormLang.Stage2.LogicInstanceGuestSpecialize
import FormLang.Stage2.LogicInstanceGuestPrepare

/-! Traverse *all* original nodes, even when new triples are being
appended, and all zero-based cache columns. `indices = 0` takes the
`advance` branch immediately. The checker later indexes from one. -/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

variable {d : Plan} {s t u : St} {p a i : Nat} {body : Body}

theorem Plan.next (row : d.RowAt p) : p+3 = d.stop ∨ d.RowAt (p+3) := by
  have hi : p+3 ≤ d.stop := row.2.1
  have mod : p%3 = d.first%3 := row.2.2
  have := d.aligned
  by_cases eq : p+3 = d.stop
  · exact .inl eq
  exact .inr ⟨Nat.le_trans row.1 (by omega),show p+3+3 ≤ d.stop by omega,
    show (p+3)%3 = d.first%3 by omega⟩

theorem Plan.binder (row : d.RowAt p) (tag : d.tag p = 3) :
    Original d.src p 3 (d.left p) 0 ∧ ∃ b : Body, Seen d.name d.src (d.left p) (b.specialize 0) := by
  obtain ⟨b,seen⟩ := d.binders row tag
  cases seen with
  | all orig sub =>
    have eq : d.left p = _ := congrArg (fun t => t.2.1) orig.words
    rw [eq]; exact ⟨orig,b,sub⟩

/-- Exact memo values for *all* instance tables, not just used indices. -/
structure Complete (d : Plan) (s : St) : Prop extends State d s where
  filled : ∀ {p i}, d.RowAt p → d.tag p = 3 → i < d.width → s.mem (d.slot (d.left p) i) ≠ 0

theorem Complete.entry (h : Complete d s) (orig : Original d.src p 3 a 0)
    (seen : Seen d.name d.src a (body.specialize 0)) (hi : i < d.width) :
    Mark d s (s.mem (d.slot a i)) (body.specialize (i+1)) := by
  have left : d.left p = a := congrArg (fun t => t.2.1) orig.words
  have tag : d.tag p = 3 := congrArg Prod.fst orig.words
  exact h.cache seen hi (left ▸ h.filled orig.row tag hi)

private def Prior (d : Plan) (s t : St) := ∀ {p i}, d.RowAt p → i < d.width →
  s.mem (d.slot p i) ≠ 0 → t.mem (d.slot p i) = s.mem (d.slot p i)

private theorem Prior.trans (st : Prior d s t) (tu : Prior d t u) : Prior d s u := by
  intro q j row bound live
  have eq := st row bound live
  exact (tu row bound (by rwa [eq])).trans eq

private theorem column (st : State d s) (stack : s.regs R.stack = 6000)
    (pc : s.regs R.pc = p) (orig : Original d.src p 3 a 0)
    (seen : Seen d.name d.src a (body.specialize 0)) (bound : s.regs R.n < d.width)
    (pass : ¬Rejected B.instance_loop s) : ∃ t, Run B.instance_loop s B.instance_loop t ∧
      State d t ∧ t.regs R.stack = 6000 ∧ t.regs R.pc = p ∧ t.regs R.n = s.regs R.n + 1 ∧
      Prior d s t ∧ t.mem (d.slot a (s.regs R.n)) ≠ 0 := by
  have ne : s.regs R.n ≠ s.regs R.indices := by rw [st.width]; omega
  let start := setReg s R.node (s.mem (s.regs R.pc+524289))
  have path : Run B.instance_loop s B.specialize start :=
    .no (decide_eq_false ne) (.assign (.label .refl))
  have call : Call d start a (s.regs R.n) 6000 body :=
    ⟨st.regs rfl rfl rfl rfl,seen,rfl,bound,stack,by decide⟩
  have node : start.regs R.node = a := by
    change s.mem (s.regs R.pc+524289) = _
    rw [pc]; exact (st.read orig (by decide)).2.1
  obtain ⟨t,run,ret⟩ := (specialize call node).resolve_left (noReject pass path)
  have next : Run B.resume t B.instance_loop (setReg t R.n (t.regs R.n+1)) :=
    .yes (decide_eq_true ret.stack) (.assign (.jump .refl))
  have live := ret.value.pos ret.state
  rw [← ret.cached] at live
  exact ⟨_,(path.trans run).trans next,ret.state.regs rfl rfl rfl rfl,ret.stack,
    ret.pc.trans pc,congrArg (·+1) ret.index,fun row hi nz => ret.effects.hit row hi nz,live⟩

private theorem columns (st : State d s) (stack : s.regs R.stack = 6000)
    (pc : s.regs R.pc = p) (orig : Original d.src p 3 a 0)
    (seen : Seen d.name d.src a (body.specialize 0)) (bound : s.regs R.n ≤ d.width)
    (pass : ¬Rejected B.instance_loop s) : ∃ t, Run B.instance_loop s B.advance t ∧
      State d t ∧ t.regs R.stack = 6000 ∧ t.regs R.pc = p ∧ Prior d s t ∧
      ∀ i, s.regs R.n ≤ i → i < d.width → t.mem (d.slot a i) ≠ 0 := by
  generalize size : d.width - s.regs R.n = n
  induction n generalizing s with
  | zero =>
    have eq : s.regs R.n = s.regs R.indices := by rw [st.width]; omega
    exact ⟨s,.yes (decide_eq_true eq) .refl,st,stack,pc,fun _ _ _ => rfl,
      fun i lo hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨t,run,st',stack',pc',next,old,live⟩ := column st stack pc orig seen (by omega) pass
    obtain ⟨u,tail,state,sp,pos,kept,done⟩ := ih st' stack' pc' (by omega) (noReject pass run) (by omega)
    refine ⟨u,run.trans tail,state,sp,pos,old.trans kept,?_⟩
    intro i lo hi
    by_cases eq : i = s.regs R.n
    · subst i; rw [kept seen.row hi live]; exact live
    exact done i (by omega) hi

private theorem universal (st : State d s) (stack : s.regs R.stack = 6000)
    (pc : s.regs R.pc = p) (row : d.RowAt p) (pass : ¬Rejected B.universal s) :
    ∃ t, Run B.universal s B.advance t ∧ State d t ∧ t.regs R.stack = 6000 ∧
      t.regs R.pc = p ∧ Prior d s t ∧
      (d.tag p = 3 → ∀ i, i < d.width → t.mem (d.slot (d.left p) i) ≠ 0) := by
  have hi : p+3 ≤ d.stop := row.2.1
  have more : s.regs R.pc ≠ s.regs R.q := by rw [pc,st.q]; omega
  have tag : s.mem (s.regs R.pc+524288) = d.tag p := by rw [pc,st.tag row]
  by_cases all : d.tag p = 3
  · obtain ⟨orig,body,seen⟩ := Plan.binder row all
    have path : Run B.universal s B.instance_loop (setReg s R.n 0) :=
      .no (decide_eq_false more) (.no (decide_eq_false (fun ne => ne (tag.trans all)))
        (.assign (.label .refl)))
    have start : State d (setReg s R.n 0) := st.regs rfl rfl rfl rfl
    obtain ⟨t,run,state,sp,pos,prior,done⟩ := columns start stack pc orig seen (Nat.zero_le _)
      (noReject pass path)
    exact ⟨t,path.trans run,state,sp,pos,prior,fun _ i => done i (Nat.zero_le _)⟩
  have skip : s.mem (s.regs R.pc+524288) ≠ 3 := by rwa [tag]
  exact ⟨s,.no (decide_eq_false more) (.yes (decide_eq_true skip) .refl),
    st,stack,pc,fun _ _ _ => rfl,fun impossible => False.elim (all impossible)⟩

private theorem scan (st : State d s) (stack : s.regs R.stack = 6000)
    (pc : s.regs R.pc = p) (cursor : p = d.stop ∨ d.RowAt p) (pass : ¬Rejected B.universal s) :
    ∃ t, Run B.universal s B.tables t ∧ State d t ∧ Prior d s t ∧
      ∀ {q i}, d.RowAt q → p ≤ q → d.tag q = 3 → i < d.width →
        t.mem (d.slot (d.left q) i) ≠ 0 := by
  generalize fuel : d.stop - p = n
  induction n using Nat.strongRecOn generalizing p s with
  | ind n ih =>
    rcases cursor with eq | row
    · have atEnd : s.regs R.pc = s.regs R.q := pc.trans (eq.trans st.q.symm)
      refine ⟨s,.yes (decide_eq_true atEnd) .refl,st,fun _ _ _ => rfl,?_⟩
      intro q i rq le
      have : q+3 ≤ d.stop := rq.2.1
      omega
    obtain ⟨t,path,state,sp,pos,prior,done⟩ := universal st stack pc row pass
    let next := setReg t R.pc (t.regs R.pc+3)
    have advance : Run B.advance t B.universal next := .assign (.jump .refl)
    have restart : State d next := state.regs rfl rfl rfl rfl
    have hi : p+3 ≤ d.stop := row.2.1
    have run := path.trans advance
    obtain ⟨u,tail,final,kept,filled⟩ := ih (d.stop-(p+3)) (by omega) restart sp
      (congrArg (·+3) pos) (Plan.next row) (noReject pass run) rfl
    refine ⟨u,run.trans tail,final,prior.trans (show Prior d t u from kept),?_⟩
    intro q i rq le tag bound
    by_cases eq : p = q
    · subst q
      obtain ⟨_,body,seen⟩ := Plan.binder row tag
      have live := done tag i bound
      exact fun zero => live ((kept seen.row bound live).symm.trans zero)
    exact filled rq (Plan.apart row rq (by omega)) tag bound

/-- The first scan terminates at the frozen `q`, independent of how many
fresh instance triples it appends. -/
theorem universals (st : State d s) (pass : ¬Rejected B.universals s) :
    ∃ t, Run B.universals s B.tables t ∧ Complete d t := by
  let u := setReg (setReg s R.pc (s.mem 5002)) R.stack 6000
  have path : Run B.universals s B.universal u := .assign (.assign (.label .refl))
  have init : State d u := st.regs rfl rfl rfl rfl
  obtain ⟨t,tail,state,_,filled⟩ := scan init rfl st.first
    (.inr ⟨Nat.le_refl _,d.bounds.2.1,rfl⟩) (noReject pass path)
  exact ⟨t,path.trans tail,state,fun row => filled row row.1⟩

theorem allInstances (d : Plan) : Rejected B.parsed d.src ∨
    ∃ t, Run B.parsed d.src B.tables t ∧ Complete d t := by
  by_cases bad : Rejected B.parsed d.src
  · exact .inl bad
  obtain ⟨s,run,state,_,_⟩ := prepare d
  obtain ⟨t,tail,done⟩ := universals state (noReject bad run)
  exact .inr ⟨_,run.trans tail,done⟩

end FormLang.Stage2.LogicParserGuest.Instances
