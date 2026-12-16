import FormLang.Stage2.TermParserGuestGrammarDeclaration

/-! Install the new global only after writing its commit pair. Prove that
old global IDs, all later token triples and the quoted snapshots survive.
The final four stores publish the count, declaration count, status and
length at their actual addresses. -/
namespace FormLang.Stage2.TermParserGuest.Grammar
open TermSource SelfHost SelfHost.Stage1

structure Before (e : Env) (g : Globals) (ws tape : Bytes) (s : St) : Prop
    extends Session e g ws s where
  room : s.regs R.n ≤ e.mode.limit
  stack : s.regs R.stack = 10000
  scope : s.regs R.scope = 20000
  lo : 2300000 ≤ s.regs R.tok
  hi : s.regs R.tok + tape.length ≤ 4700000
  tapeAt : At s.mem (s.regs R.tok) tape

structure Published (e : Env) (count : Nat) (ws : Bytes) (u : St) : Prop where
  declarations : count ≤ 16384
  countAt : u.mem 524285 = count
  capacity : ws.length ≤ 2 * e.mode.limit
  aligned : ws.length % 2 = 0
  frame : At u.mem 1048576 (ws.length / 2 :: ws)
  length : u.mem 524287 = ws.length + 1

variable {e : Env} {c : Context} {g : Globals} {ws name x : Bytes} {s u : St}

private theorem number_new (fresh : name ∉ g) : number (g ++ [name]) name = g.length + 1 := by
  have hit : (g ++ [name]).idxOf? name = some g.length := by
    induction g with
    | nil => simp
    | cons n g ih =>
      simp only [List.mem_cons,not_or] at fresh
      simp [List.idxOf?_cons,Ne.symm fresh.1,ih fresh.2]
  simp [number,hit]

private theorem number_keep (ne : x ≠ name) : number (g ++ [name]) x = number g x := by
  have same : (g ++ [name]).idxOf? x = g.idxOf? x := by
    induction g with
    | nil => simp [Ne.symm ne]
    | cons n g ih => simp only [List.cons_append,List.idxOf?_cons,ih]
  rw [number,same]; rfl

private def install (s : St) :=
  let n := s.regs R.globals + 1
  store (setReg s R.globals n) (s.regs R.name + 3) n

private theorem registered (h : Inv c [] [] ws [] s) (live : c.e.tab.valid name)
    (addr : c.name = c.e.tab.addr name) (fresh : name ∉ c.g) (room : s.regs R.n ≤ c.e.mode.limit) :
    Session c.e (c.g ++ [name]) ws (install s) ∧ Input c [] (install s).mem ((install s).regs R.tok) := by
  have ptr := h.name.trans addr
  have range := c.e.tab.bounds live
  have cap := h.limit
  have limit := h.budget
  have count := h.n
  have keep : ∀ i, i < 4700000 ∨ 8000000 ≤ i → (install s).mem i = s.mem i := by
    intro i hi
    exact ite_eq_right (by omega : i ≠ s.regs R.name+3)
  refine ⟨⟨?_,h.budget,?_,?_,?_,h.n,h.out,?_⟩,h.input.frame fun i _ hi => keep i (.inl hi)⟩
  · rw [keep _ (by decide)]; exact h.dirty
  · change s.regs R.globals + 1 = _; simp [h.globals]
  · intro x known
    change Isa.upd s.mem (s.regs R.name+3) (s.regs R.globals+1) (c.e.tab.addr x+3) = _
    rw [upd_apply,ptr,h.globals]
    by_cases same : x = name
    · subst x; rw [ite_eq_left rfl,number_new fresh]
    · have diff : c.e.tab.addr x ≠ c.e.tab.addr name := mt (c.e.tab.inj known live) same
      rw [ite_eq_right (by omega),h.table known,number_keep same]
  · exact fun i hi => (h.copied i hi).frame fun j hj => keep j (by omega)
  · exact At_frame h.data fun i lo hi => keep i (by omega)

private def finished (s : St) :=
  let r := store (store s 1048576 (s.regs R.n)) 524285 (s.regs R.globals)
  store (store r 524286 0) 524287 (s.regs R.out - 1048576)

private theorem finish (h : Session e g ws s) (ok : Success B.finish s u)
    (room : s.regs R.n ≤ e.mode.limit) (cap : g.length ≤ 16384) : Published e g.length ws u := by
  have eq := (ok.after (q := B.halt) (t := finished s)
    (.store (.store (.store (.store (.jump .refl)))))).eq
  subst u
  have count := h.n
  refine ⟨cap,?_,by omega,by omega,At_cons.mpr ⟨?_,?_⟩,?_⟩
  · simp [finished,store,h.globals]
  · simp [finished,store]; omega
  · apply At_frame h.data
    intro i lo _
    simp (disch := omega) only [finished,store,upd_apply,ite_eq_right]
  · simp [finished,store,h.out]; omega

/-- Success on this line either reaches the next declaration with its
intact tape and extended globals, or publishes the entire prefixed frame.
The delimiter test, not a guessed row count, chooses the continuation. -/
theorem commit (h : Inv c [] [] ws [] s) (ok : Success B.commit s u)
    (live : c.e.tab.valid name) (addr : c.name = c.e.tab.addr name) (fresh : name ∉ c.g)
    (cap : c.g.length < 16384) :
    if c.last then Published c.e (c.g.length + 1) (ws ++ [c.decl,0]) u else
    ∃ t, Before c.e (c.g ++ [name]) (ws ++ [c.decl,0]) c.rest t ∧ Success B.declaration t u := by
  by_cases full : s.regs R.n ≥ s.regs R.budget
  · exact False.elim ((ok.after (q := B.invalid) (.yes (decide_eq_true full) .refl)).invalid h.dirty)
  let a := pair s (s.regs R.decl) 0
  let t := install a
  have bound := h.limit
  have budget := h.budget
  have room : a.regs R.n ≤ c.e.mode.limit := by change s.regs R.n + 1 ≤ _; omega
  have written : Inv c [] [] (ws ++ [c.decl,0]) [] a := by
    have step : Inv c [] [] (ws ++ [s.regs R.decl,0]) [] a := h.pair _ _ (by omega)
    rw [h.decl] at step
    exact step
  obtain ⟨post,tokens⟩ := registered written live addr fresh room
  have after : Success (B.commit.drop 7) t u := ok.after (.no (decide_eq_false full)
    (.store (.store (.assign (.assign (.assign (.store .refl)))))))
  obtain ⟨delimiter,_,tape,hi⟩ := tokens.nil
  split
  · rename_i last
    have nul : t.mem (t.regs R.tok) = 0 := delimiter.trans (ite_eq_left last)
    have done : Success B.finish t u := after.after (.yes (decide_eq_true nul) .refl)
    have size : (c.g ++ [name]).length ≤ 16384 := by simp; omega
    simpa only [List.length_append,List.length_cons,List.length_nil] using finish post done room size
  · rename_i more
    have lf : t.mem (t.regs R.tok) ≠ 0 := by rw [delimiter,ite_eq_right more]; decide
    have next : Success B.declaration (advance t) u := after.after
      (.no (decide_eq_false lf) (.assign (.jump .refl)))
    have lo : 2300000 ≤ t.regs R.tok + 3 := Nat.le_trans tokens.lo (Nat.le_add_right _ _)
    exact ⟨advance t,⟨⟨post.dirty,post.budget,post.globals,post.table,post.copied,post.n,post.out,post.data⟩,
      room,h.stack,h.scope,lo,hi,tape⟩,next⟩

end FormLang.Stage2.TermParserGuest.Grammar
