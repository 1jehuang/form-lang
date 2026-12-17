import FormLang.Stage2.ModuleGuestBlocked
import FormLang.Stage2.ModuleGuestTrie

/-!
# Rejection at the shared declaration and dependency scanner

A bad name need not be a successful `readName`. Follow the maximal
identifier, including any allocations it triggers, before deciding whether
punctuation is present. Only the status and length cells have to survive a
failing lookup. These are paths in the named natural-number machine.
-/
namespace FormLang.Stage2.ModuleGuest.Trie
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ImportsGuest.Trie (Dict field)

variable {s t : St} {xs n : Cells} {d e : Dict} {prior : List Decl} {node : Nat}

private def spaceLoop (before : Bool) := if before then B.name_space else B.separator
private def spaceExit (before : Bool) := if before then B.read_name else B.punctuation

private structure Skipped (before : Bool) (s t : St) (xs : Cells) : Prop where
  run : Run (spaceLoop before) s (spaceExit before) t
  mem : t.mem = s.mem
  regs : ∀ r, r ≠ R.p → t.regs r = s.regs r
  pos : s.regs R.p ≤ t.regs R.p
  stop : t.regs R.p + (strip xs).length = t.regs R.stop
  data : At t.mem (t.regs R.p) (strip xs)
  more : ∃ rest, strip xs = t.mem (t.regs R.p) :: rest

/-- Both loops branch to `missing_name` if all remaining bytes are spaces. -/
private theorem blanks (before : Bool) (stop : s.regs R.p + xs.length = s.regs R.stop)
    (data : At s.mem (s.regs R.p) xs) :
    Blocked (spaceLoop before) s ∨ ∃ t, Skipped before s t xs := by
  induction xs generalizing s with
  | nil =>
    have done : s.regs R.p ≥ s.regs R.stop := Nat.le_of_eq stop.symm
    have path : Run (spaceLoop before) s B.missing_name s := by
      cases before <;> exact .yes (decide_eq_true done) .refl
    exact .inl (Blocked.missing_name.same path rfl)
  | cons c cs ih =>
    rw [List.length_cons] at stop
    obtain ⟨hd,tl⟩ := At_cons.mp data
    have below : ¬ s.regs R.p ≥ s.regs R.stop := by omega
    by_cases small : c ≤ 32
    · let u := setReg s R.p (s.regs R.p + 1)
      have low : ¬ s.mem (s.regs R.p) > 32 := by omega
      have step : Run (spaceLoop before) s (spaceLoop before) u := by
        cases before <;> exact .no (decide_eq_false below) (.no (decide_eq_false low)
          (.assign (.jump .refl)))
      have limit : u.regs R.p + cs.length = u.regs R.stop := by
        change s.regs R.p + 1 + cs.length = s.regs R.stop; omega
      rcases ih limit tl with h | ⟨t,a⟩
      · exact .inl (h.same step rfl)
      have eq : strip (c :: cs) = strip cs := by simp [strip,space,small]
      refine .inr ⟨t,step.trans a.run,a.mem,fun r p => (a.regs r p).trans (ite_eq_right p),
        Nat.le_trans (Nat.le_succ _) a.pos,?_,?_,?_⟩
      · rw [eq]; exact a.stop
      · rw [eq]; exact a.data
      · rw [eq]; exact a.more
    · have eq : strip (c :: cs) = c :: cs := by simp [strip,space,small]
      have big : s.mem (s.regs R.p) > 32 := by omega
      have exit : Run (spaceLoop before) s (spaceExit before) s := by
        cases before <;> exact .no (decide_eq_false below) (.yes (decide_eq_true big) .refl)
      exact .inr ⟨s,exit,rfl,fun _ _ => rfl,Nat.le_refl _,by rw [eq,List.length_cons]; exact stop,
        by rw [eq]; exact data,cs,by rw [eq,hd]⟩

/-- The first byte outside the identifier is not necessarily a space or
one of the expected delimiters. Include every gap in the ASCII tests. -/
private theorem nonletter {c : Nat} (below : s.regs R.p < s.regs R.stop)
    (read : s.mem (s.regs R.p) = c) (bad : identChar c = false) :
    Run B.identifier s B.name_done (setReg s R.ch c) := by
  subst c
  have invalid := of_decide_eq_false bad
  let b := s.mem (s.regs R.p)
  refine .no (decide_eq_false (Nat.ne_of_lt below)) (.assign (.no (decide_eq_false
    (show b ≠ 95 by omega)) ?_))
  by_cases low : b < 48
  · exact .yes (decide_eq_true low) .refl
  refine .no (decide_eq_false low) (.no (decide_eq_false (show ¬ b ≤ 57 by omega)) ?_)
  by_cases gap : b < 65
  · exact .yes (decide_eq_true gap) .refl
  refine .no (decide_eq_false gap) (.no (decide_eq_false (show ¬ b ≤ 90 by omega)) ?_)
  by_cases high : b < 97
  · exact .yes (decide_eq_true high) .refl
  exact .no (decide_eq_false high) (.yes (decide_eq_true (show b > 122 by omega)) .refl)

private theorem endIdent (stop : s.regs R.p + (xs.dropWhile identChar).length = s.regs R.stop)
    (data : At s.mem (s.regs R.p) (xs.dropWhile identChar)) :
    ∃ t, Run B.identifier s B.name_done t ∧ t.mem = s.mem ∧
      ∀ r, r ≠ R.ch → t.regs r = s.regs r := by
  have max := List.head?_dropWhile_not identChar xs
  cases eq : xs.dropWhile identChar with
  | nil =>
    rw [eq,List.length_nil,Nat.add_zero] at stop
    exact ⟨s,.yes (decide_eq_true stop) .refl,rfl,fun _ _ => rfl⟩
  | cons c cs =>
    rw [eq] at max data stop
    rw [List.length_cons] at stop
    exact ⟨_,nonletter (by omega) (At_cons.mp data).1 max,rfl,fun _ ne => ite_eq_right ne⟩

/-- An empty spelling or an exhausted suffix is a real failure path,
not a requirement on the input. Otherwise expose the actual next byte. -/
private theorem endName (stop : s.regs R.p + (xs.dropWhile identChar).length = s.regs R.stop)
    (data : At s.mem (s.regs R.p) (xs.dropWhile identChar)) :
    Blocked B.identifier s ∨ (s.regs R.p ≠ s.regs R.start ∧ ∃ t rest,
      Run B.identifier s B.punctuation t ∧ t.mem = s.mem ∧ t.regs R.node = s.regs R.node ∧
      t.regs R.arg = s.regs R.arg ∧ strip (xs.dropWhile identChar) = t.mem (t.regs R.p) :: rest) := by
  obtain ⟨u,done,mem,regs⟩ := endIdent stop data
  have pos : u.regs R.p = s.regs R.p := regs _ (by decide)
  have start : u.regs R.start = s.regs R.start := regs _ (by decide)
  by_cases empty : u.regs R.p = u.regs R.start
  · have miss : Run B.name_done u B.missing_name u := .yes (decide_eq_true empty) .refl
    exact .inl (Blocked.missing_name.same (done.trans miss) mem)
  let v := setReg u R.link (u.regs R.p)
  have path : Run B.identifier s B.separator v :=
    done.trans (.no (decide_eq_false empty) (.assign (.label .refl)))
  have lim : v.regs R.p + (xs.dropWhile identChar).length = v.regs R.stop := by
    change u.regs R.p + _ = u.regs R.stop
    rw [pos,regs R.stop (by decide),stop]
  have raw : At v.mem (v.regs R.p) (xs.dropWhile identChar) := by
    change At u.mem (u.regs R.p) _
    rwa [mem,pos]
  rcases blanks false lim raw with h | ⟨t,a⟩
  · exact .inl (h.same path mem)
  obtain ⟨rest,head⟩ := a.more
  exact .inr ⟨by rwa [pos,start] at empty,t,rest,path.trans a.run,a.mem.trans mem,
    (a.regs _ (by decide)).trans (regs _ (by decide)),
    (a.regs _ (by decide)).trans (regs _ (by decide)),head⟩

private theorem blockedAfterGrowth {pc : Cursor} (h : Blocked pc t)
    (path : Run B.name_space s pc t) (growth : Growth d e s.mem t.mem) :
    Blocked B.name_space s :=
  h.before path (growth.frame _ (by decide) (.inl (by decide)))
    (growth.frame _ (by decide) (.inl (by decide)))

private structure Arrival (d e : Dict) (s t : St) (xs n : Cells) : Prop where
  run : Run B.name_space s B.punctuation t
  growth : Growth d e s.mem t.mem
  present : e n ≠ 0
  node : t.regs R.node = e n
  arg : t.regs R.arg = s.regs R.arg
  parsed : ∃ rest, readName xs (t.mem (t.regs R.p)) = some (n,rest)

/-- Charge up to one new node per remaining byte. The walk can therefore
intern a previously unseen name even if the delimiter is wrong or absent. -/
private theorem inspect (heap : Heap d (s.regs R.heap) s.mem)
    (room : s.regs R.heap + 6*xs.length ≤ 8500000) (lo : 8500000 ≤ s.regs R.p)
    (stop : s.regs R.p + xs.length = s.regs R.stop) (bound : s.regs R.stop ≤ 9286433)
    (data : At s.mem (s.regs R.p) xs) :
    Blocked B.name_space s ∨ ∃ e t n, Arrival d e s t xs n := by
  rcases blanks true stop data with h | ⟨u,a⟩
  · exact .inl h
  let b := setReg (setReg u R.start (u.regs R.p)) R.link 5000
  have start : Run B.name_space s B.identifier b :=
    a.run.trans (.assign (.assign (.label .refl)))
  have split : (strip xs).takeWhile identChar ++ (strip xs).dropWhile identChar = strip xs :=
    List.takeWhile_append_dropWhile
  have raw := a.data
  have lim := a.stop
  rw [←split] at raw lim
  rw [List.length_append] at lim
  cases name : (strip xs).takeWhile identChar with
  | nil =>
    rw [name,List.nil_append] at raw
    rw [name,List.length_nil,Nat.zero_add] at lim
    rcases endName (s := b) (xs := strip xs) lim raw with h | ⟨ne,_⟩
    · exact .inl (h.same start a.mem)
    · exact False.elim (ne rfl)
  | cons c cs =>
    rw [name] at raw lim
    obtain ⟨word,tail⟩ := At_append.mp raw
    have good : (c :: cs).all identChar = true := by rw [←name]; exact List.all_takeWhile
    have here : Heap d (b.regs R.heap) b.mem := by
      change Heap d (u.regs R.heap) u.mem
      rw [a.mem,a.regs R.heap (by decide)]; exact heap
    have pos := a.pos
    have last := a.regs R.stop (by decide)
    have space : b.regs R.heap + 6*(c :: cs).length ≤ 8500000 := by
      change u.regs R.heap + _ ≤ _
      rw [a.regs R.heap (by decide)]; omega
    have live : b.regs R.p + (c :: cs).length ≤ b.regs R.stop := by
      change u.regs R.p + _ ≤ u.regs R.stop; omega
    obtain ⟨e,v,path,w⟩ := letters (s := b) (x := []) here (.inl rfl) rfl
      (Nat.le_trans lo pos) (.inr space) live word good
    have growth : Growth d e s.mem v.mem := by rw [←a.mem]; exact w.growth
    have advance : v.regs R.p = u.regs R.p + (c :: cs).length := w.p
    have limit : v.regs R.p + ((strip xs).dropWhile identChar).length = v.regs R.stop := by
      have same : v.regs R.stop = u.regs R.stop :=
        w.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
      omega
    have input : DataFrame u.mem v.mem := fun i l _ => w.growth.frame i (by omega) (.inr l)
    have remain : At v.mem (v.regs R.p) ((strip xs).dropWhile identChar) := by
      rw [advance]
      exact At_frame tail fun i l h => input i (by omega) (by omega)
    rcases endName limit remain with h | ⟨_,t,rest,finish,mem,node,arg,head⟩
    · exact .inl (blockedAfterGrowth h (start.trans path) growth)
    have mode : v.regs R.arg = u.regs R.arg :=
      w.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
    refine .inr ⟨e,t,c :: cs,start.trans (path.trans finish),by rw [mem]; exact growth,
      w.present,node.trans w.node,arg.trans (mode.trans (a.regs _ (by decide))),rest,?_⟩
    simp [readName,name,head]

/-- A declaration without a fresh colon-terminated name stops before any
name is marked, even if scanning its bytes allocated new trie nodes. -/
theorem Live.blocked (a : Live prior s) (arg : s.regs R.arg = 0)
    (lo : 8500000 ≤ s.regs R.p) (stop : s.regs R.p + xs.length = s.regs R.stop)
    (bound : s.regs R.stop ≤ 9286433) (data : At s.mem (s.regs R.p) xs)
    (size : nameSize prior + xs.length ≤ 786432)
    (bad : ¬ ∃ n rest, readName xs 58 = some (n,rest) ∧ n ∉ prior.map Decl.name) :
    Blocked B.name_space s := by
  obtain ⟨d,b⟩ := a
  have used := b.budget
  rw [List.map_map] at used
  change s.regs R.heap ≤ 3700000 + 6*nameSize prior at used
  rcases inspect b.heap (by omega) lo stop bound data with h | ⟨e,t,n,w⟩
  · exact h
  refine blockedAfterGrowth ?_ w.run w.growth
  have mode : ¬ t.regs R.arg ≠ 0 := not_not_intro (w.arg.trans arg)
  by_cases wrong : t.mem (t.regs R.p) ≠ 58
  · have path : Run B.punctuation t B.invalid t :=
      .no (decide_eq_false mode) (.yes (decide_eq_true wrong) .refl)
    exact Blocked.invalid.same path rfl
  obtain ⟨rest,parsed⟩ := w.parsed
  rw [Decidable.not_not.mp wrong] at parsed
  have old : n ∈ prior.map Decl.name := Decidable.byContradiction fun fresh =>
    bad ⟨n,rest,parsed,fresh⟩
  have flag : field e t.mem 3 n ≠ 0 := by rw [w.growth.flags,b.flags,ite_eq_left old]; decide
  rw [field.eq w.present,←w.node] at flag
  have path : Run B.punctuation t B.duplicate (setReg t R.name (t.regs R.node)) :=
    .no (decide_eq_false mode) (.no (decide_eq_false wrong)
      (.assign (.yes (decide_eq_true flag) .refl)))
  exact Blocked.duplicate.same path rfl

/-- The current name, nonlogical names and undeclared prefixes cannot
supply an earlier goal. Lookup may allocate but preserves the +4 map. -/
theorem Marked.blocked (a : Marked prior n node s) (arg : s.regs R.arg = 1)
    (lo : 8500000 ≤ s.regs R.p) (stop : s.regs R.p + xs.length = s.regs R.stop)
    (bound : s.regs R.stop ≤ 9286433) (data : At s.mem (s.regs R.p) xs)
    (size : nameSize prior + n.length + xs.length ≤ 786432)
    (bad : ¬ ∃ dep rest g, readName xs 59 = some (dep,rest) ∧ Earlier prior dep g) :
    Blocked B.name_space s := by
  obtain ⟨d,b,_⟩ := a
  have used := b.budget
  rw [List.map_cons,List.sum_cons,List.map_map] at used
  change s.regs R.heap ≤ 3700000 + 6*(n.length + nameSize prior) at used
  rcases inspect b.heap (by omega) lo stop bound data with h | ⟨e,t,dep,w⟩
  · exact h
  refine blockedAfterGrowth ?_ w.run w.growth
  have mode : t.regs R.arg ≠ 0 := by rw [w.arg,arg]; decide
  by_cases wrong : t.mem (t.regs R.p) ≠ 59
  · have path : Run B.punctuation t B.bad_use t :=
      .yes (decide_eq_true mode) (.yes (decide_eq_true wrong) .refl)
    exact Blocked.bad_use.same path rfl
  obtain ⟨rest,parsed⟩ := w.parsed
  rw [Decidable.not_not.mp wrong] at parsed
  have missing : field e t.mem 4 dep = 0 := by
    rw [w.growth.starts]
    apply Decidable.byContradiction
    intro nz
    obtain ⟨g,old⟩ := b.facts.sound dep nz
    exact bad ⟨dep,rest,g,parsed,old⟩
  rw [field.eq w.present,←w.node] at missing
  have path : Run B.punctuation t B.bad_use (setReg t R.start (t.mem (t.regs R.node + 4))) :=
    .yes (decide_eq_true mode) (.no (decide_eq_false wrong)
      (.assign (.yes (decide_eq_true missing) .refl)))
  exact Blocked.bad_use.same path rfl

end FormLang.Stage2.ModuleGuest.Trie
