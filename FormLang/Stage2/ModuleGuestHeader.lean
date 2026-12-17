import FormLang.Stage2.ModuleGuestStage

/-! Repeated declaration dispatch. `row` scans the physical LF- or
NUL-delimited row, `header` selects the declaration kind, then a successful
fresh identifier walk is followed by the real flag and count stores. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure LineAt (d : Decl) (s : St) : Prop where
  mode : s.regs R.mode ≠ 0
  low : 8500000 ≤ s.regs R.line
  high : s.regs R.line + d.line.length ≤ 9286433
  words : ∃ sep, (sep = 10 ∨ sep = 0) ∧ At s.mem (s.regs R.line) (d.line ++ [sep])

structure Begun (text : Cells) (s t : St) : Prop where
  run : Run B.row s B.name_space t
  mem : t.mem = s.mem
  kind : t.regs R.kind = 3 ↔ token text = ascii "def"
  arg : t.regs R.arg = 0
  p : t.regs R.p = s.regs R.line + (token text).length
  stop : t.regs R.stop = s.regs R.line + text.length
  line : t.regs R.line = s.regs R.line
  mode : t.regs R.mode = s.regs R.mode
  heap : t.regs R.heap = s.regs R.heap
  names : t.regs R.names = s.regs R.names
  terms : t.regs R.terms = s.regs R.terms
  out : t.regs R.out = s.regs R.out

variable {trie : TrieAPI} {s t u : St} {d : Decl} {x : Bound} {xs : List Bound}
  {src : Source} {body : Cells} {prior : List Decl}

theorem LineAt.data (h : LineAt d s) : At s.mem (s.regs R.line) d.line := by
  obtain ⟨_,_,data⟩ := h.words
  exact (At_append.mp data).1

/-- Facts used before rule-specific processing. In particular opening a
name does not require that dependency resolution will later succeed. -/
structure Opening (prior : List Decl) (d : Decl) : Prop where
  parsed : read d.line = some d
  clean : ∀ c ∈ d.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127
  fresh : d.name ∉ prior.map Decl.name
  heap : nameSize prior + d.name.length ≤ 786432

theorem RowSpec.opening (spec : RowSpec src xs x) : Opening (previous xs) x.decl :=
  ⟨spec.parsed,spec.clean,spec.fresh,spec.heap⟩

namespace HeaderPath

theorem start {line : Cells} (h : Header line s t) : ∃ u, Begun line s u := by
  have line : t.regs R.line = s.regs R.line := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have mode : t.regs R.mode = s.regs R.mode := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have heap : t.regs R.heap = s.regs R.heap := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have names : t.regs R.names = s.regs R.names := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have terms : t.regs R.terms = s.regs R.terms := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have out : t.regs R.out = s.regs R.out := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases key : t.regs R.key = 1651430
  · let z := setReg (setReg t R.kind 3) R.arg 0
    have path : Run B.header t B.name_space z :=
      .assign (.yes (decide_eq_true key) (.assign (.label .refl)))
    exact ⟨z,h.run.trans path,h.mem,⟨fun _ => h.key.mp key,fun _ => rfl⟩,rfl,
      h.p,h.stop,line,mode,heap,names,terms,out⟩
  · let z := setReg (setReg (setReg t R.kind 3) R.kind 0) R.arg 0
    have path : Run B.header t B.name_space z :=
      .assign (.no (decide_eq_false key) (.assign (.label (.assign (.label .refl)))))
    have nope : z.regs R.kind ≠ 3 := by exact (by decide : (0 : Nat) ≠ 3)
    exact ⟨z,h.run.trans path,h.mem,⟨fun eq => False.elim (nope eq),
      fun eq => False.elim (key (h.key.mpr eq))⟩,rfl,h.p,h.stop,line,mode,heap,names,terms,out⟩

private def claim (s : St) : St :=
  let z := setReg s R.name (s.regs R.node)
  let z := store z (s.regs R.node + 3) 1
  let z := store (store z 5003 (s.regs R.start)) 5004 (s.regs R.link)
  store z 524285 (z.mem 524285 + 1)

private theorem claim_path (arg : s.regs R.arg = 0) (colon : s.mem (s.regs R.p) = 58)
    (free : s.mem (s.regs R.node + 3) = 0) : Run B.punctuation s B.classify (claim s) :=
  .no (decide_eq_false (fun h : s.regs R.arg ≠ 0 => h arg))
    (.no (decide_eq_false (fun h : s.mem (s.regs R.p) ≠ 58 => h colon))
      (.assign (.no (decide_eq_false (fun h : s.mem (s.regs R.node + 3) ≠ 0 => h free))
        (.store (.store (.store (.store .refl)))))))

private theorem claim_count (lo : 3700000 ≤ s.regs R.node) :
    (claim s).mem 524285 = s.mem 524285 + 1 := by
  change Isa.upd s.mem (s.regs R.node + 3) 1 524285 + 1 = _
  rw [upd_apply,ite_eq_right (by omega)]

private theorem claim_memory (s : St) {a : Nat} (h : a ≠ 5003) (k : a ≠ 5004) (n : a ≠ 524285) :
    (claim s).mem a = (store s (s.regs R.node + 3) 1).mem a := by
  simp only [claim,store,setReg,Isa.upd,ite_eq_right h,ite_eq_right k,ite_eq_right n]

private theorem claim_table (s : St) : TableFrame (store s (s.regs R.node + 3) 1) (claim s) :=
  ⟨rfl,claim_memory _ (by decide) (by decide) (by decide),
    fun _ _ _ => claim_memory _ (by omega) (by omega) (by omega),
    fun _ _ _ => claim_memory _ (by omega) (by omega) (by omega)⟩

private theorem claim_high (h : s.regs R.node + 6 ≤ 8500000) (a : Nat) (big : 8500000 ≤ a) :
    (claim s).mem a = s.mem a := by
  rw [claim_memory _ (by omega) (by omega) (by omega)]
  exact ite_eq_right (by omega)

private theorem register (loc : LineAt d s) (read : readName (d.line.dropWhile (!space ·)) 58 = some (d.name,body))
    (b : Begun d.line s t) (f : Fresh d.name body t u)
    (mark : trie.Marked prior d.name (u.regs R.node) (store u (u.regs R.node + 3) 1)) :
    Registered trie prior d s (claim u) := by
  have line : u.regs R.line = s.regs R.line := (f.regs _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans b.line
  have stop : u.regs R.stop = s.regs R.line + d.line.length := (f.regs _ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans b.stop
  have keep (a : Nat) (ok : Apart a) : (claim u).mem a = s.mem a := by
    unfold Apart at ok
    rw [claim_memory _ (by omega) (by omega) (by omega)]
    change Isa.upd u.mem (u.regs R.node + 3) 1 a = _
    have node := f.node
    rw [upd_apply,ite_eq_right (by omega),f.frame a ok.1 ok.2.2.2,b.mem]
  have data : SourceData d (claim u) := by
    obtain ⟨ne,_,lead,gap,eq⟩ := name_span read
    have len := congrArg List.length (line_split d)
    rw [eq] at len
    simp only [List.length_append,List.length_cons] at len
    refine ⟨f.start,f.link,?_,?_,?_,?_,?_,ne,?_⟩
    · exact At_frame f.name fun a lo _ => claim_high f.node.2 a (Nat.le_trans f.start lo)
    · exact line.symm ▸ loc.low
    · change u.regs R.stop = u.regs R.line + d.line.length
      rw [line,stop]
    · exact stop.symm ▸ loc.high
    · change At (claim u).mem (u.regs R.line) d.line
      rw [line]
      exact At_frame loc.data fun a lo _ => keep a (by have := loc.low; unfold Apart; omega)
    · exact List.length_pos_iff.mp (by omega)
  refine ⟨trie.marked_frame mark (claim_table u),f.node,data,?_,?_,line,?_,?_,?_,keep⟩
  · rw [claim_count f.node.1,f.frame 524285 (by decide) (by decide),b.mem]
  · exact (f.regs R.mode (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b.mode
  · exact (f.regs R.out (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b.out
  · exact (f.regs R.names (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b.names
  · exact (f.regs R.terms (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b.terms

structure Claimed (trie : TrieAPI) (prior : List Decl) (d : Decl) (body : Cells) (s t : St) : Prop where
  run : Run B.row s B.classify t
  reg : Registered trie prior d s t
  kind : t.regs R.kind = 3 ↔ token d.line = ascii "def"
  text : At t.mem (t.regs R.p + 1) body
  stop : t.regs R.p + 1 + body.length = t.regs R.stop

/-- Reservation precedes rule search. Only the identifier and colon need
have parsed, even if the remainder of the statement will be refused. -/
theorem reserve (loc : LineAt d s) (live : trie.Live prior s) (b : Begun d.line s t)
    (fresh : d.name ∉ prior.map Decl.name) (heap : nameSize prior + d.name.length ≤ 786432)
    (read : readName (d.line.dropWhile (!space ·)) 58 = some (d.name,body)) :
    ∃ u, Claimed trie prior d body s u := by
  have line := loc.data
  have eq := line_split d
  rw [←eq] at line
  have raw : At t.mem (t.regs R.p) (d.line.dropWhile (!space ·)) := by
    rw [b.mem,b.p]; exact (At_append.mp line).2
  have len := congrArg List.length eq
  rw [List.length_append] at len
  have active : trie.Live prior t := trie.live_frame live (.of_eq b.mem b.heap)
  obtain ⟨u,f,mark⟩ := trie.fresh active fresh heap read
    (by rw [b.p]; have := loc.low; omega) (by rw [b.p,b.stop]; omega)
    (by rw [b.stop]; exact loc.high) raw
  have arg : u.regs R.arg = 0 := (f.regs _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans b.arg
  have kind : u.regs R.kind = t.regs R.kind := f.regs _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have stop : u.regs R.stop = t.regs R.stop := f.regs _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have start := f.start; have link := f.link; have punct := f.punct
  exact ⟨claim u,b.run.trans (f.run.trans (claim_path arg f.colon f.free)),
    register loc read b f mark,by change u.regs R.kind = 3 ↔ _; rw [kind,b.kind],
    At_frame (a := u.regs R.p + 1) f.body (fun a lo _ => claim_high f.node.2 a (by omega)),f.stop.trans stop.symm⟩

theorem run (root : RootAPI) (spec : Opening prior d) (loc : LineAt d s)
    (live : trie.Live prior s)
    (read : readName (d.line.dropWhile (!space ·)) 58 = some (d.name,body)) :
    ∃ t, Claimed trie prior d body s t := by
  obtain ⟨sep,last,data⟩ := loc.words
  obtain ⟨_,head⟩ := root.header spec.parsed spec.clean last data loc.mode
  obtain ⟨t,b⟩ := start head
  exact reserve loc live b spec.fresh spec.heap read

end HeaderPath
end FormLang.Stage2.ModuleGuest
