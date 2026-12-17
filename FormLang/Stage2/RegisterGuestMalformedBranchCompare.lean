import FormLang.Stage2.RegisterGuestBranchCompare

/-!
# The comparison cut on an arbitrary physical line

The left operand has stopped. Decode the next one or two cells with the
actual guards at `comparison`, `order` and `equals`. In particular an
adjacent third `=` is *not* an assumption violation: it becomes the first
cell of the right operand. A separated second `=` fails at `equals`.
-/
namespace FormLang.Stage2.RegisterGuest.MalformedBranch
open NamedControl (Cmp MarkedRow)
open NamedParse (Names Token)

variable {d : Dict} {ns vs : Names} {ts xs ys : MarkedRow} {s t : St}
  {m : Nat → Nat} {p : Nat}

def Stops (start : Cursor) (s : St) : Prop :=
  ∃ t, Run start s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287

theorem Stops.before {a b : Cursor} (run : Run a s b t)
    (same : ∀ i, 524285 ≤ i → t.mem i = s.mem i) (stop : Stops b t) : Stops a s := by
  obtain ⟨u,last,split,total⟩ := stop
  exact ⟨u,run.trans last,split.trans (same _ (by decide)),total.trans (same _ (by decide))⟩

/-- Only the unconsumed part of the physical row is needed at each cut. -/
structure Input (d : Dict) (ns vs : Names) (s : St) (ts : MarkedRow) : Prop where
  sym : Symbols d ns vs s.mem
  keys : Keys d s.mem
  tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])
  clean : ∀ tok ∈ ts, tok.1 ≠ Token.eol
  lo : 1500000 ≤ s.regs R.p
  pc : 10000 ≤ s.regs R.pc

theorem Input.skip (h : Input d ns vs s ts) (eq : ts = xs ++ ys)
    (pos : t.regs R.p = s.regs R.p + 3*xs.length) (pc : 10000 ≤ t.regs R.pc)
    (same : ∀ i, 1500000 ≤ i → t.mem i = s.mem i) : Input d ns vs t ys := by
  have tape := h.tape
  rw [eq,List.append_assoc] at tape
  have lo : 1500000 ≤ t.regs R.p := by rw [pos]; exact Nat.le_trans h.lo (Nat.le_add_right _ _)
  refine ⟨h.sym.frame fun i hi _ => same i (by omega),
    h.keys.transport (.refl _) fun i hi _ => same i hi,?_,?_,lo,pc⟩
  · rw [pos]
    exact (Tape.append_iff.mp tape).2.frame fun i hi _ => same i (by omega)
  · intro tok mem
    exact h.clean tok (by rw [eq]; exact List.mem_append_right _ mem)

private theorem punctuation {b : Nat} (sym : Symbols d ns vs m)
    (tape : Tape d m p (ts ++ [lf])) (code : m p = b) (lo : 32 < b) (hi : b ≤ 127) :
    ∃ g us, ts = (.sym b,g) :: us := by
  cases ts with
  | nil =>
    have line : m p = 10 := tape.1.code
    omega
  | cons tok ts =>
    have hit := tape.1.code.symm.trans code
    have ok := tape.1.ok
    refine ⟨tok.2,ts,congrArg (· :: ts) (Prod.ext ?_ rfl)⟩
    cases h : tok.1 <;> rw [h] at hit ok <;> simp only [tag,known] at hit ok
    · have := (sym.bounds _ ok).1
      omega
    · omega
    · exact congrArg Token.sym hit
    · omega

private def save (s : St) : St :=
  setReg (setReg (setReg s R.target (s.regs R.left)) R.cmp (s.mem (s.regs R.p)))
    R.p (s.regs R.p + 3)

private def extra (s : St) : St :=
  setReg (setReg s R.cmp (s.regs R.cmp + 100)) R.p (s.regs R.p + 3)

private def Order (b : Nat) : Prop := b = 60 ∨ b = 62
private def First (b : Nat) : Prop := b = 33 ∨ b = 61 ∨ Order b

private theorem read (s : St) : Stops B.comparison s ∨
    (Order (s.mem (s.regs R.p)) ∧ Run B.comparison s B.right (save s)) ∨
    (First (s.mem (s.regs R.p)) ∧ Run B.comparison s B.equals (save s)) := by
  let b := s.mem (s.regs R.p)
  have start : Run B.comparison s (B.comparison.drop 3) (save s) :=
    Run.assign (Run.assign (Run.assign Run.refl))
  by_cases bang : b = 33
  · exact .inr (.inr ⟨.inl bang,start.trans (Run.yes (l := .equals) (decide_eq_true bang) Run.refl)⟩)
  have more := start.trans (Run.no (decide_eq_false bang) Run.refl)
  by_cases eq : b = 61
  · exact .inr (.inr ⟨.inr (.inl eq),more.trans (Run.yes (l := .equals) (decide_eq_true eq) Run.refl)⟩)
  have rest := more.trans (Run.no (decide_eq_false eq) Run.refl)
  by_cases ord : Order b
  · have order : Run B.comparison s B.order (save s) := by
      rcases ord with lt | gt
      · exact rest.trans (Run.yes (l := .order) (decide_eq_true lt) Run.refl)
      · refine rest.trans (Run.no (decide_eq_false (show b ≠ 60 by omega)) ?_)
        exact Run.no (decide_eq_false (not_not_intro gt)) (Run.label Run.refl)
    by_cases single : s.mem (s.regs R.p + 3) ≠ 61
    · exact .inr (.inl ⟨ord,order.trans (Run.yes (l := .right) (decide_eq_true single) Run.refl)⟩)
    · exact .inr (.inr ⟨.inr (.inr ord),order.trans (Run.no (decide_eq_false single) (Run.label Run.refl))⟩)
  · have lt : b ≠ 60 := fun h => ord (.inl h)
    have gt : b ≠ 62 := fun h => ord (.inr h)
    exact .inl ⟨save s,rest.trans (Run.no (decide_eq_false lt)
      (Run.yes (l := .halt) (decide_eq_true gt) Run.refl)),rfl,rfl⟩

private theorem equals (s : St) : Stops B.equals s ∨
    (s.mem (s.regs R.p) = 61 ∧ s.mem (s.regs R.p + 1) = 0 ∧ Run B.equals s B.right (extra s)) := by
  by_cases eq : s.mem (s.regs R.p) = 61
  · by_cases adj : s.mem (s.regs R.p + 1) = 0
    · refine .inr ⟨eq,adj,Run.no (decide_eq_false (not_not_intro eq)) ?_⟩
      exact Run.no (decide_eq_false (not_not_intro adj)) (Run.assign (Run.assign (Run.label Run.refl)))
    · exact .inl ⟨s,Run.no (decide_eq_false (not_not_intro eq))
        (Run.yes (l := .halt) (decide_eq_true adj) Run.refl),rfl,rfl⟩
  · exact .inl ⟨s,Run.yes (l := .halt) (decide_eq_true eq) Run.refl,rfl,rfl⟩

/-- A live mode-four call carries the physical tag of the exact comparison
spelling, even when no valid right operand follows. -/
theorem compare_or_halt (h : Input d ns vs s ts) : Stops B.comparison s ∨
    ∃ (c : Cmp) (g : Bool) (us : MarkedRow) (t : St), ts = c.spelling g ++ us ∧
      Run B.comparison s B.expression t ∧
      t.mem = s.mem ∧ Input d ns vs t us ∧ t.regs R.cmp = c.tag ∧ t.regs R.mode = 4 := by
  let b := s.mem (s.regs R.p)
  rcases read s with stop | ⟨ord,run⟩ | ⟨first,run⟩
  · exact .inl stop
  · unfold Order at ord
    obtain ⟨g,us,split⟩ := punctuation h.sym h.tape rfl (by omega) (by omega)
    obtain ⟨c,spell,code⟩ : ∃ c : Cmp, c.spelling g = [(.sym b,g)] ∧ b = c.tag := by
      change b = 60 ∨ b = 62 at ord
      rcases ord with lt | gt
      · exact ⟨.lt,by rw [lt]; rfl,lt⟩
      · exact ⟨.gt,by rw [gt]; rfl,gt⟩
    refine .inr ⟨c,g,us,setReg (save s) R.mode 4,by rw [spell]; exact split,
      run.trans (Run.assign (Run.jump (l := .expression) Run.refl)),rfl,?_,code,rfl⟩
    exact h.skip (xs := [(.sym b,g)]) split rfl h.pc (fun _ _ => rfl)
  · rcases equals (save s) with stop | ⟨eq,adj,more⟩
    · exact .inl (Stops.before run (fun _ _ => rfl) stop)
    unfold First Order at first
    obtain ⟨g,us,split⟩ := punctuation h.sym h.tape rfl (by omega) (by omega)
    have tape := h.tape
    rw [split] at tape
    have tail : Tape d s.mem (s.regs R.p + 3) (us ++ [lf]) := tape.2
    obtain ⟨j,ys,rfl⟩ := punctuation h.sym tail eq (by decide) (by decide)
    have zero : j.toNat = 0 := tail.1.gap.symm.trans adj
    have tight : j = false := by cases j <;> simp at zero ⊢
    subst j
    obtain ⟨c,spell,code⟩ : ∃ c : Cmp, c.spelling g = [(.sym b,g),(.sym 61,false)] ∧
        b + 100 = c.tag := by
      change b = 33 ∨ b = 61 ∨ b = 60 ∨ b = 62 at first
      rcases first with ne | eq | lt | gt
      · rw [ne]; exact ⟨.ne,rfl,rfl⟩
      · rw [eq]; exact ⟨.eq,rfl,rfl⟩
      · rw [lt]; exact ⟨.le,rfl,rfl⟩
      · rw [gt]; exact ⟨.ge,rfl,rfl⟩
    refine .inr ⟨c,g,ys,setReg (extra (save s)) R.mode 4,by rw [spell]; exact split,
      (run.trans more).trans (Run.assign (Run.jump (l := .expression) Run.refl)),rfl,?_,code,rfl⟩
    exact h.skip (xs := [(.sym b,g),(.sym 61,false)]) split rfl h.pc (fun _ _ => rfl)

end FormLang.Stage2.RegisterGuest.MalformedBranch
