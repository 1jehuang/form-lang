import FormLang.Stage2.ImportsGuestSafeTrie
import FormLang.Stage2.ImportsGuestSafeFinish

/-! Common safety argument for file names and import references. Charge
at most one five-word node per letter, and exclude an empty spelling before
using the node register. Each successful exit has its own continuation. -/
namespace FormLang.Stage2.ImportsGuest.Safety

structure Intern (b : Bool) (xs : Tickets) (s t : St) : Prop extends Change s t where
  db : Heap b (s.regs R.limit) (t.regs R.heap) t.mem xs
  node : Node (t.regs R.heap) (t.regs R.node)
  pos : s.regs R.p < t.regs R.p
  growth : t.regs R.heap ≤ s.regs R.heap + 5 * (t.regs R.p - s.regs R.p)

variable {s t u : St} {b : Bool} {xs : Tickets}

private structure Walk (b : Bool) (xs : Tickets) (s t : St) : Prop extends Change s t where
  db : Heap b (s.regs R.limit) (t.regs R.heap) t.mem xs
  link : Link (t.regs R.heap) (t.regs R.link)
  node : s.regs R.p < t.regs R.p → Node (t.regs R.heap) (t.regs R.node)
  lo : s.regs R.p ≤ t.regs R.p
  hi : t.regs R.p ≤ s.regs R.stop
  growth : t.regs R.heap ≤ s.regs R.heap + 5 * (t.regs R.p - s.regs R.p)

private def readChar (t : St) := setReg t R.ch (t.mem (t.regs R.p))

private def advance (u : St) :=
  setReg (setReg u R.link (u.regs R.node + 2)) R.p (u.regs R.p + 1)

private theorem Walk.readChar (w : Walk b xs s t) : Walk b xs s (readChar t) :=
  ⟨⟨⟨w.start,w.stop,w.limit,w.mode,w.root,w.raw,w.budget,w.sp,w.out,w.requests⟩,
    w.mono,w.same,w.ptr⟩,w.db,w.link,w.node,w.lo,w.hi,w.growth⟩

private theorem Walk.next (w : Walk b xs s t) (lt : t.regs R.p < s.regs R.stop)
    (m : Match b (s.regs R.limit) xs t u) : Walk b xs s (advance u) := by
  have step : Change u (advance u) :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,Nat.le_refl _,fun _ _ _ => rfl,fun _ _ => rfl⟩
  have ch := (w.toChange.trans m.toChange).trans step
  have cursor : (advance u).regs R.p = t.regs R.p + 1 := congrArg (· + 1) m.cursor
  have lo := w.lo
  have g := w.growth
  have g' := m.growth
  obtain ⟨floor,hi,align⟩ := m.node
  refine ⟨ch,m.db,?_,fun _ => m.node,by omega,by omega,?_⟩
  · change Link (u.regs R.heap) (u.regs R.node + 2)
    exact .inr ⟨by omega,by omega,by omega⟩
  · change u.regs R.heap ≤ _; omega

/-- Only the interval guards and the zero terminator affect resource use.
All the letter tests can either continue or reject safely. -/
private theorem letterChecks (go : Guard B.accepted t) :
    Guard (B.letter.drop 4) t := by
  refine .skip ⟨trivial,trivial⟩ ?_
  refine .branch ⟨trivial,trivial⟩ (fun _ => go) ?_
  refine fun _ => .branch ⟨trivial,trivial⟩ (fun _ => go) ?_
  refine fun _ => .branch ⟨trivial,trivial⟩ (fun _ => badName _) ?_
  refine fun _ => .branch ⟨trivial,trivial⟩ (fun _ => go) ?_
  refine fun _ => .branch ⟨trivial,trivial⟩ (fun _ => badName _) ?_
  refine fun _ => .branch ⟨trivial,trivial⟩ (fun _ => go) ?_
  iterate 3 refine fun _ => .branch ⟨trivial,trivial⟩ (fun _ => badName _) ?_
  exact fun _ => .label go

private theorem walk (w : Walk b xs s t) (start : s.regs R.start = s.regs R.p)
    (lo : 5000 < s.regs R.p) (len : s.regs R.p < s.regs R.stop) (hi : s.regs R.stop ≤ 4797152)
    (room : s.regs R.heap + 5 * (s.regs R.stop - s.regs R.p) ≤ 15285765)
    (zero : ∀ {u}, Intern b xs s u → u.regs R.p < s.regs R.stop →
      s.mem (u.regs R.p) = 0 → Guard B.indexed_name u)
    (stop : ∀ {u}, Intern b xs s u → u.regs R.p = s.regs R.stop →
      u.regs R.p < s.regs R.limit → Guard B.lookup u) : Guard B.letter t := by
  induction fuel : s.regs R.stop - t.regs R.p using Nat.strongRecOn generalizing t with
  | ind fuel ih =>
    have low := w.lo
    have high := w.hi
    have cap := w.growth
    refine .check ⟨trivial,trivial⟩ ?_
    intro ok
    have limit : ¬ t.regs R.p ≥ t.regs R.limit := of_decide_eq_false ok
    rw [w.limit] at limit
    refine .branch ⟨trivial,trivial⟩ ?_ ?_
    · intro eq
      have endp : t.regs R.p = t.regs R.stop := of_decide_eq_true eq
      rw [w.stop] at endp
      exact stop ⟨w.toChange,w.db,w.node (by omega),by omega,cap⟩ endp (by omega)
    intro more
    have ne : t.regs R.p ≠ t.regs R.stop := of_decide_eq_false more
    rw [w.stop] at ne
    have lt : t.regs R.p < s.regs R.stop := by omega
    refine .assign (by import_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_)
    · intro endp
      by_cases pos : s.regs R.p < t.regs R.p
      · have nul : t.mem (t.regs R.p) = 0 := of_decide_eq_true endp
        rw [w.same _ (by omega) (by omega)] at nul
        exact zero (u := readChar t) ⟨w.readChar.toChange,w.db,w.node pos,pos,cap⟩ lt nul
      have eq : t.regs R.p = t.regs R.start := by rw [w.start,start]; omega
      exact .yes ⟨trivial,trivial⟩ (decide_eq_true eq) .halt
    intro _
    refine letterChecks (t := readChar t) (accepted w.db (by change t.regs R.heap ≤ _; omega) w.link ?_)
    intro u m
    have room' : u.regs R.heap ≤ t.regs R.heap + 5 := m.growth
    have ptr : u.regs R.p = t.regs R.p := m.cursor
    have := m.node.2.1
    refine .assign (by import_bounds) (.assign (by import_bounds) (.jump ?_))
    have step := w.readChar.next lt m
    exact ih (s.regs R.stop - (u.regs R.p + 1)) (by omega) step rfl

theorem intern (db : Heap b (s.regs R.limit) (s.regs R.heap) s.mem xs)
    (start : s.regs R.start = s.regs R.p) (lo : 5000 < s.regs R.p)
    (len : s.regs R.p < s.regs R.stop) (hi : s.regs R.stop ≤ 4797152)
    (room : s.regs R.heap + 5 * (s.regs R.stop - s.regs R.p) ≤ 15285765)
    (zero : ∀ {u}, Intern b xs s u → u.regs R.p < s.regs R.stop →
      s.mem (u.regs R.p) = 0 → Guard B.indexed_name u)
    (stop : ∀ {u}, Intern b xs s u → u.regs R.p = s.regs R.stop →
      u.regs R.p < s.regs R.limit → Guard B.lookup u) : Guard B.intern s := by
  refine .assign trivial (.label (walk ?_ start lo len hi room zero stop))
  refine ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,Nat.le_refl _,fun _ _ _ => rfl,
    fun _ _ => rfl⟩,db,.inl rfl,?_,Nat.le_refl _,Nat.le_of_lt len,Nat.le_add_right _ _⟩
  exact fun bad => False.elim (Nat.lt_irrefl _ bad)

end FormLang.Stage2.ImportsGuest.Safety
