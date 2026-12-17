import FormLang.Stage2.ImportsGuestDfsSpace

/-!
# Representation of a DFS cut

The active stack pairs each ancestor node with the actual resume pointer
saved before descent. A state-2 mark represents either a completed spelling
or a previously requested one. The queue stores the latter in insertion
order, whereas the semantic state stores both lists newest first.
-/
namespace FormLang.Stage2.ImportsGuest.Dfs
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie

def stamps (active : List Cells) (st : State) (x : Cells) : Nat :=
  if x ∈ active then 1 else if x ∈ stems st.done ∨ x ∈ st.missing then 2 else 0

def asked (missing : List Cells) := missing.reverse.flatMap (· ++ [0])

structure Queue (s : St) (missing : List Cells) : Prop where
  data : At s.mem 1850000 (asked missing)
  cursor : s.regs R.requests = 1850000 + (asked missing).length
  bound : s.regs R.requests ≤ 2636432

/-- These are properties of RAM, not a ghost execution. -/
def Saved (d : Dict) (m : Mem) : Stack → Prop
  | [] => True
  | (name,src) :: stack => Saved d m stack ∧ d name ≠ 0 ∧ m (sp stack) = d name ∧
      TextAt m (m (sp stack + 1)) src ∧ Bytes src

structure Bank (files : List File) (active : List Cells) (st : State) (d : Dict) (s : St) : Prop where
  db : Directory files d (s.regs R.heap) s.mem
  marks : field d s.mem 4 = stamps active st
  mode : s.regs R.mode = 2
  limit : s.regs R.limit = 4797152
  unpublished : s.mem 524287 = 0

structure Active (files : List File) (name : Cells) (stack : Stack) (st : State) (d : Dict) (s : St) :
    Prop extends Bank files (path name stack) st d s where
  queue : Queue s st.missing
  depth : stack.length ≤ 63
  top : s.regs R.sp = sp stack
  saved : Saved d s.mem stack
  live : d name ≠ 0
  node : s.mem (sp stack) = d name

structure Scan (files : List File) (name : Cells) (stack : Stack) (st : State) (src : Cells) (d : Dict)
    (s : St) : Prop extends Active files name stack st d s where
  bytes : Bytes src
  text : TextAt s.mem (s.regs R.p) src
  pending : s.regs R.pending = 0
  out : Written s (emit st.done)
  room : Room s (fuel files name stack st.done src)

structure Resume (files : List File) (name : Cells) (stack : Stack) (st : State) (src : Cells) (d : Dict)
    (s : St) : Prop extends Active files name stack st d s where
  bytes : Bytes src
  text : TextAt s.mem (s.mem (sp stack + 1)) src
  out : Written s (emit st.done)
  room : Room s (fuel files name stack st.done src)

structure Lookup (files : List File) (name : Cells) (stack : Stack) (st : State) (key rest : Cells)
    (d : Dict) (s : St) : Prop extends Resume files name stack st rest d s where
  found : d key ≠ 0
  cursor : s.regs R.node = d key
  start : 2700000 ≤ s.regs R.start
  stop : s.regs R.stop = s.regs R.start + key.length
  span : s.regs R.stop < 4797152
  data : At s.mem (s.regs R.start) key
  keyValid : identifier key = true
  descend : Room s (fuel files name stack st.done rest + 1)
  request : s.regs R.requests + key.length + 1 + fuel files name stack st.done rest ≤ 2636433

structure Done (files : List File) (name : Cells) (stack : Stack) (st : State) (body : Cells)
    (d : Dict) (s : St) : Prop extends Active files name stack st d s where
  pending : s.regs R.pending = 0 ↔ body = []
  out : Written s (emit st.done ++ Line.written (sp stack) (1048576 + (emit st.done).length) body)
  room : Room s (later files name stack st.done)

variable {files : List File} {active : List Cells} {stack : Stack} {st : State}
  {key name src : Cells} {d e : Dict} {s t : St} {m n : Mem} {missing : List Cells}

theorem asked_cons : asked (key :: missing) = asked missing ++ (key ++ [0]) := by
  simp [asked]

theorem Queue.empty (a : Queue s missing) : s.regs R.requests = 1850000 ↔ missing = [] := by
  rw [a.cursor]
  cases missing with
  | nil => simp [asked]
  | cons => simp [asked_cons]

theorem Queue.frame (a : Queue s missing) (cursor : t.regs R.requests = s.regs R.requests)
    (same : ∀ i, 1850000 ≤ i → i < s.regs R.requests → t.mem i = s.mem i) : Queue t missing :=
  ⟨At_frame a.data (fun i lo hi => same i lo (a.cursor.symm ▸ hi)),cursor.trans a.cursor,
    by rw [cursor]; exact a.bound⟩

theorem Saved.frame (a : Saved d m stack) (ext : Extends d e)
    (words : ∀ i, 5002 ≤ i → i < sp stack → n i = m i)
    (text : ∀ i, 2700000 ≤ i → i < 4797152 → n i = m i) : Saved e n stack := by
  induction stack with
  | nil => trivial
  | cons f stack ih =>
    obtain ⟨name,src⟩ := f
    obtain ⟨saved,nz,node,data,bytes⟩ := a
    rw [sp_cons] at words
    have lo : 5002 ≤ sp stack := Nat.le_add_right _ _
    refine ⟨ih saved (fun _ _ _ => words _ (by omega) (by omega)),?_,?_,?_,bytes⟩
    · rw [ext _ nz]; exact nz
    · rw [words _ lo (by omega),node,ext _ nz]
    · rw [words _ (by omega) (by omega)]; exact data.frame text

theorem Active.bounds (a : Active files name stack st d s) :
    5002 ≤ s.regs R.sp ∧ s.regs R.sp ≤ 5128 := by
  rw [a.top,sp]; have := a.depth; omega

theorem Scan.input (a : Scan files name stack st src d s) : Line.Input s src := by
  refine ⟨a.bytes,a.text.text,a.text.lower,a.text.upper,a.pending,a.bounds,?_⟩
  have := a.out.out; have := a.room.out; omega

theorem Bank.frame (a : Bank files active st d s) (mode : t.regs R.mode = s.regs R.mode)
    (limit : t.regs R.limit = s.regs R.limit) (heap : t.regs R.heap = s.regs R.heap)
    (root : t.mem 5000 = s.mem 5000) (count : t.mem 524287 = s.mem 524287)
    (high : ∀ i, 2700000 ≤ i → t.mem i = s.mem i) : Bank files active st d t := by
  obtain ⟨db,marks⟩ := a.db.frame root high
  exact ⟨by rw [heap]; exact db,marks.trans a.marks,mode.trans a.mode,limit.trans a.limit,
    count.trans a.unpublished⟩

theorem Active.frame (a : Active files name stack st d s) (bank : Bank files (path name stack) st e t)
    (ext : Extends d e) (top : t.regs R.sp = s.regs R.sp)
    (requests : t.regs R.requests = s.regs R.requests)
    (words : ∀ i, 5002 ≤ i → i ≤ s.regs R.sp → t.mem i = s.mem i)
    (queue : ∀ i, 1850000 ≤ i → i < s.regs R.requests → t.mem i = s.mem i)
    (text : ∀ i, 2700000 ≤ i → i < 4797152 → t.mem i = s.mem i) :
    Active files name stack st e t := by
  refine ⟨bank,a.queue.frame requests queue,a.depth,top.trans a.top,
    a.saved.frame ext (fun _ lo hi => words _ lo (by rw [a.top]; omega)) text,?_,?_⟩
  · rw [ext _ a.live]; exact a.live
  · rw [words (sp stack) (Nat.le_add_right _ _) (Nat.le_of_eq a.top.symm),a.node,ext _ a.live]

theorem Active.advance {k : Nat} (a : Active files name stack st d s)
    (inv : Inv e (t.regs R.heap) t.mem) (step : Advance d e s t k) : Active files name stack st e t := by
  have bound := a.bounds
  have cap := a.queue.bound
  refine a.frame ⟨a.db.advance inv step,step.mark.trans a.marks,step.mode.trans a.mode,
    step.limit.trans a.limit,(step.same _ (by decide) (by decide)).trans a.unpublished⟩
    step.keep step.sp step.requests ?_ ?_ ?_
  all_goals exact fun _ _ _ => step.same _ (by omega) (by omega)

end FormLang.Stage2.ImportsGuest.Dfs
