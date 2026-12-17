import FormLang.Stage2.ImportsGuestSpan

/-! Stem interning and the first write of each source pointer. The
`[node+3]` guard also covers a file named by a proper prefix of an earlier
file. The parent node may exist, but its source slot is still clear. -/
namespace FormLang.Stage2.ImportsGuest.Index
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie

variable {seen : List File} {s : St} {d : Dict} {x : Cells}

structure Selected (seen : List File) (d e : Dict) (s t : St) (x : Cells) : Prop where
  db : Directory seen e (t.regs R.heap) t.mem
  keep : Extends d e
  mark : field e t.mem 4 = field d s.mem 4
  same : ∀ i, 2700000 ≤ i → i < 4797152 → t.mem i = s.mem i
  count : t.mem 524287 = s.mem 524287
  node : t.regs R.node = e x
  present : e x ≠ 0
  start : t.regs R.start = s.regs R.p
  p : t.regs R.p = s.regs R.p + x.length
  mode : t.regs R.mode = s.regs R.mode
  raw : t.regs R.raw = s.regs R.raw
  root : t.regs R.root = s.regs R.root
  limit : t.regs R.limit = s.regs R.limit
  budget : t.regs R.budget = s.regs R.budget
  growth : t.regs R.heap ≤ s.regs R.heap + 5 * x.length

private def beginName (s : St) := setReg (setReg s R.start (s.regs R.p)) R.stop (s.regs R.limit)

theorem select (db : Directory seen d (s.regs R.heap) s.mem)
    (lo : 2700000 ≤ s.regs R.p) (limit : s.regs R.limit = 4797152)
    (room : s.regs R.p + x.length < 4797152) (input : At s.mem (s.regs R.p) (x ++ [0]))
    (bytes : Bytes x) (ne : x ≠ []) (ok : s.regs R.mode = 0 ∨ identifier x = true) :
    ∃ e t, Run B.stem s B.indexed_name t ∧ Selected seen d e s t x := by
  obtain ⟨data,nul⟩ := At_append.mp input
  have enter : Run B.stem s B.intern (beginName s) := Run.assign (Run.assign (Run.label Run.refl))
  have room' : s.regs R.p + x.length < s.regs R.limit := by omega
  obtain ⟨e,t,path,a,loc⟩ := intern (s := beginName s) db.trie rfl lo limit room'
    (Nat.le_of_lt room') data bytes ne ok
  have ptr : t.regs R.p = s.regs R.p + x.length := a.p
  have cap : t.regs R.limit = s.regs R.limit := a.limit
  have stop : t.regs R.stop = t.regs R.limit := a.stop.trans cap.symm
  have zero : t.mem (t.regs R.p) = 0 := by
    rw [ptr,a.same _ (by omega) (by omega)]
    exact (At_cons.mp nul).1
  have last := end_stem (by omega) stop zero
  have old : Directory seen d ((beginName s).regs R.heap) (beginName s).mem := db
  exact ⟨e,_,enter.trans (path.trans last),old.advance (t := t) loc.inv a,a.keep,a.mark,
    fun i _ _ => a.same i (by omega) (by omega),a.same _ (by decide) (by decide),
    loc.name,loc.present,a.start,ptr,a.mode,a.raw,
    a.root,cap,a.budget,a.growth⟩

def bindSource (s : St) : St :=
  let root := if s.regs R.mode = 0 then s.regs R.node else s.regs R.root
  let t := setReg (setReg s R.root root) R.p (s.regs R.p + 1)
  store t (s.regs R.node + 3) (s.regs R.p + 1)

private theorem bind (nonempty : s.regs R.p ≠ s.regs R.start)
    (width : s.regs R.p ≤ s.regs R.start + 255) (free : s.mem (s.regs R.node + 3) = 0) :
    Run B.indexed_name s B.span (bindSource s) := by
  refine Run.no (decide_eq_false nonempty) (Run.no (decide_eq_false (Nat.not_lt_of_ge width))
    (Run.no (decide_eq_false (fun n => n free)) ?_))
  unfold bindSource
  by_cases mode : s.regs R.mode = 0
  · rw [ite_eq_left mode]
    exact Run.no (decide_eq_false (fun n => n mode))
      (Run.assign (Run.label (Run.assign (Run.store (Run.label Run.refl)))))
  · have id : setReg s R.root (s.regs R.root) = s := by
      refine NamedScalar.State.ext ?_ rfl
      funext i
      by_cases k : i = R.root
      · subst i; rfl
      · exact ite_eq_right k
    dsimp only
    rw [ite_eq_right mode,id]
    exact Run.yes (l := .source) (decide_eq_true mode) (Run.assign (Run.store (Run.label Run.refl)))

variable {t : St} {e : Dict} {f : File}

theorem Selected.bind (a : Selected seen d e s t f.1) (new : f.1 ∉ stems seen)
    (size : 0 < f.1.length ∧ f.1.length ≤ 255) (text : TextAt s.mem (t.regs R.p + 1) f.2) :
    let u := bindSource t
    Run B.indexed_name t B.span u ∧ Directory (seen ++ [f]) e (u.regs R.heap) u.mem ∧
      field e u.mem 4 = field d s.mem 4 ∧ u.mem (u.regs R.node + 3) = u.regs R.p ∧
      ∀ i, 2700000 ≤ i → i < 4797152 → u.mem i = s.mem i := by
  have free : t.mem (t.regs R.node + 3) = 0 := by
    rw [a.node,←field.eq (m := t.mem) (k := 3) a.present]
    exact a.db.absent _ new
  have run := Index.bind (by rw [a.p,a.start]; omega) (by rw [a.p,a.start]; omega) free
  obtain ⟨db,marks⟩ := a.db.insert (f := f) a.present new (text.frame a.same)
  have loc := a.db.trie.bounds _ a.present
  have address := a.node
  refine ⟨run,?_,?_,ite_eq_left rfl,?_⟩
  · change Directory _ _ (t.regs R.heap) (Isa.upd t.mem (t.regs R.node + 3) (t.regs R.p + 1))
    rw [a.node]; exact db
  · change field _ (Isa.upd t.mem (t.regs R.node + 3) (t.regs R.p + 1)) _ = _
    rw [a.node]; exact marks.trans a.mark
  · intro i lo hi
    exact (ite_eq_right (show i ≠ t.regs R.node + 3 by omega)).trans (a.same i lo hi)

end FormLang.Stage2.ImportsGuest.Index
