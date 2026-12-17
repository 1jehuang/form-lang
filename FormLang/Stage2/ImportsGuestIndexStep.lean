import FormLang.Stage2.ImportsGuestStem

/-!
# One complete indexing iteration

`seen` is exactly the prefix whose source pointers have been set. Charging
the trie to framed bytes *other than raw text* leaves enough space to
intern references in the later DFS, including names not in the index.
-/
namespace FormLang.Stage2.ImportsGuest.Index
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie

structure Loaded (root : File) (seen todo : List File) (d : Dict) (s : St) : Prop where
  db : Directory seen d (s.regs R.heap) s.mem
  marks : field d s.mem 4 = fun _ => 0
  phase : (s.regs R.mode = 0 ∧ todo.head? = some root) ∨
    (s.regs R.mode = 1 ∧ root ∈ seen ∧ s.regs R.root = d root.1)
  lower : 2700000 ≤ s.regs R.p
  upper : s.regs R.p + (frame todo).length ≤ 4797152
  data : At s.mem (s.regs R.p) (frame todo)
  limit : s.regs R.limit = 4797152
  budget : s.regs R.budget = 786432
  count : s.regs R.raw = ProofImports.raw seen
  unpublished : s.mem 524287 = 0
  charge : s.regs R.heap + 5 * (2700000 + s.regs R.raw) ≤ 4800000 + 5 * s.regs R.p

variable {root f : File} {seen fs : List File} {s t : St} {d e : Dict}

private theorem frame_cons : frame (f :: fs) = (f.1 ++ [0]) ++ ((f.2 ++ [0]) ++ frame fs) := by
  simp [frame]

private theorem frame_pos : 0 < (frame fs).length := by simp [frame]

private theorem raw_append : raw (seen ++ fs) = raw seen + raw fs := by
  simp [raw]

private theorem fresh (ok : Snapshot true (seen ++ f :: fs)) : f.1 ∉ stems seen := by
  have uniq := ok.unique
  rw [stems,List.map_append,List.nodup_append,List.map_cons] at uniq
  exact fun h => uniq.2.2 _ h _ (.head _) rfl

private theorem Loaded.valid (a : Loaded root seen (f :: fs) d s)
    (ok : Snapshot true (seen ++ f :: fs)) : s.regs R.mode = 0 ∨ identifier f.1 = true := by
  rcases a.phase with first | ⟨_,member,_⟩
  · exact .inl first.1
  cases seen with
  | nil => contradiction
  | cons g gs => exact .inr (ok.siblings _ (List.mem_append_right _ (.head _)))

private theorem Loaded.rootBound (a : Loaded root seen (f :: fs) d s) (b : Selected seen d e s t f.1) :
    root ∈ seen ++ [f] ∧ (bindSource t).regs R.root = e root.1 := by
  change _ ∧ (if t.regs R.mode = 0 then t.regs R.node else t.regs R.root) = _
  rw [b.mode]
  rcases a.phase with ⟨first,head⟩ | ⟨later,member,found⟩
  · have eq : f = root := Option.some.inj head
    subst f
    rw [ite_eq_left first,b.node]; simp
  · rw [later,ite_eq_right (by decide),b.root,found,b.keep _ (a.db.live member)]
    exact ⟨List.mem_append_left _ member,rfl⟩

private theorem Loaded.space (a : Loaded root seen (f :: fs) d s) :
    s.regs R.p + f.1.length + 1 + f.2.length + 1 + (frame fs).length ≤ 4797152 := by
  have room := a.upper
  rw [frame_cons] at room
  simp only [List.length_append,List.length_singleton] at room
  omega

private theorem Loaded.parts (a : Loaded root seen (f :: fs) d s) :
    At s.mem (s.regs R.p) (f.1 ++ [0]) ∧
    At s.mem (s.regs R.p + f.1.length + 1) (f.2 ++ [0]) ∧
    At s.mem (s.regs R.p + f.1.length + 1 + f.2.length + 1) (frame fs) := by
  have data := a.data
  rw [frame_cons,At_append,At_append (xs := f.2 ++ [0])] at data
  simpa only [List.length_append,List.length_singleton,Nat.add_assoc] using data

private theorem Loaded.budgetRoom (a : Loaded root seen (f :: fs) d s)
    (ok : Snapshot true (seen ++ f :: fs)) : s.regs R.raw + f.2.length ≤ s.regs R.budget := by
  have cap : raw (seen ++ f :: fs) ≤ 786432 := ok.total
  rw [raw_append] at cap
  change raw seen + (f.2.length + raw fs) ≤ 786432 at cap
  rw [a.count,a.budget]; omega

/-- The successful controls of one iteration are consequences of the
snapshot guards and earlier iterations, not supplied as branch evidence. -/
theorem Loaded.step (a : Loaded root seen (f :: fs) d s) (ok : Snapshot true (seen ++ f :: fs)) :
    ∃ e t, Run B.stem s B.more t ∧ Loaded root (seen ++ [f]) fs e t := by
  have member : f ∈ seen ++ f :: fs := List.mem_append_right _ (.head _)
  obtain ⟨name,src⟩ := ok.bytes f member
  obtain ⟨ne,len,size⟩ := ok.sizes f member
  obtain ⟨stem,text,rest⟩ := a.parts
  have space := a.space
  have last := frame_pos (fs := fs)
  have lo := a.lower
  obtain ⟨e,t,path,b⟩ := select a.db lo a.limit (by omega) stem name (List.length_pos_iff.mp ne) (a.valid ok)
  have start := b.p
  have data : TextAt s.mem (t.regs R.p + 1) f.2 :=
    ⟨by omega,by omega,by rw [start]; exact text⟩
  obtain ⟨bind,db,marks,ptr,same⟩ := b.bind (fresh ok) ⟨ne,len⟩ data
  obtain ⟨rootIn,rootReg⟩ := a.rootBound b
  let u := bindSource t
  have text' : TextAt u.mem (u.regs R.p) f.2 := data.frame same
  have budget : u.regs R.raw + f.2.length ≤ u.regs R.budget := by
    change t.regs R.raw + f.2.length ≤ t.regs R.budget
    rw [b.raw,b.budget]; exact a.budgetRoom ok
  have lim : u.regs R.limit = 4797152 := b.limit.trans a.limit
  have cur : u.regs R.p = s.regs R.p + f.1.length + 1 := congrArg (· + 1) start
  obtain ⟨v,run,done⟩ := visit text'.text src (by omega) budget ptr size
  have next := done.p
  refine ⟨e,v,path.trans (bind.trans run),?_,?_,.inr ⟨done.mode,rootIn,done.root.trans rootReg⟩,
    by omega,by omega,?_,done.limit.trans lim,done.budget.trans (b.budget.trans a.budget),?_,?_,?_⟩
  · rw [done.heap,done.mem]; exact db
  · rw [done.mem]; exact marks.trans a.marks
  · rw [done.mem,next,cur]
    exact At_frame rest fun _ _ _ => same _ (by omega) (by omega)
  · rw [done.raw,raw_append]
    change t.regs R.raw + f.2.length = raw seen + (f.2.length + 0)
    rw [b.raw,a.count,Nat.add_zero]
  · rw [done.mem]
    have loc := b.db.trie.bounds _ b.present
    have node := b.node
    exact (ite_eq_right (show 524287 ≠ t.regs R.node + 3 by omega)).trans (b.count.trans a.unpublished)
  · rw [done.heap,done.raw]
    change t.regs R.heap + 5 * (2700000 + (t.regs R.raw + f.2.length)) ≤ _
    rw [b.raw]
    have := a.charge; have := b.growth; omega

end FormLang.Stage2.ImportsGuest.Index
