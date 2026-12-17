import FormLang.Stage2.HostedCompileSiblingFileRead

/-! `compile.form` lines 203-218. Scan precisely the returned source, then
write its terminator. The last branch uses the unchanged serial cursor,
not the new end of the record or the file service's register bank. -/
namespace FormLang.Stage2.HostedCompile.SiblingFile
open ProofInbox (Directory Path)
open ProofInbox.Metadata (Inputs)
open ProofImports (File)
open ProofJobs (Cells)
open ProofDriver (RAM)
open HostedFile (WriteReplies)
open SelfHost SelfHost.Stage1

variable {s t : St} {n p : Nat} {src : Cells}

private def checking (s : St) (n p : Nat) :=
  let u := setReg (store s 75 22) R.n n
  let u := setReg u R.left (s.regs R.left - n)
  setReg (setReg u R.p p) R.free (s.regs R.free + n)

private theorem diagnostic (s : St) : store (store s 75 27) 75 22 = store s 75 22 := by
  refine NamedScalar.State.ext rfl ?_
  funext a
  by_cases eq : a = 75 <;> simp [store,HostPort.store,Isa.upd,eq]

private theorem header (pass : s.mem 50005 = 1) (actual : s.mem 50006 = n) (more : n ≠ 0)
    (room : s.regs R.free + n + 1 < 2497152) :
    Run B.after_202 s B.check_import (checking s n (s.regs R.free)) [] := by
  have add : s.regs R.free + n < 2^64 := by omega
  refine Run.slot (Run.no (decide_eq_false (fun ne => ne pass))
    ⟨trivial,show 50005 < 33554432 by decide⟩ trivial ?_)
  refine Run.slot (Run.assign ⟨trivial,show 50006 < 33554432 by decide⟩ ?_)
  change Run _ (setReg (store (store s 75 27) 75 22) R.n (s.mem 50006)) _ _ _
  rw [diagnostic,actual]
  refine Run.no (decide_eq_false more) trivial trivial ?_
  exact Run.assign ⟨trivial,trivial⟩ (Run.assign trivial
    (Run.assign ⟨trivial,trivial,add⟩ (Run.label Run.refl)))

private theorem bump (s : St) (n p : Nat) :
    setReg (checking s n p) R.p (p+1) = checking s n (p+1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext a
  by_cases eq : a = R.p
  · subst a; rfl
  · simp only [checking,setReg,HostPort.setReg,eq,ite_false]

private theorem advance (inside : p < s.regs R.free + n) (room : s.regs R.free + n + 1 < 2497152)
    (nz : (checking s n p).mem p ≠ 0) :
    Run B.check_import (checking s n p)
      (if p+1 < s.regs R.free + n then B.check_import else B.import_done) (checking s n (p+1)) [] := by
  have rd : p < 33554432 := by omega
  have inc : p+1 < 2^64 := by omega
  rw [← bump]
  refine Run.no (decide_eq_false nz) ⟨trivial,rd⟩ trivial (Run.assign ⟨trivial,trivial,inc⟩ ?_)
  split
  · rename_i more
    exact Run.yes (l := .check_import) (decide_eq_true more) trivial trivial Run.refl
  · rename_i stop
    exact Run.no (decide_eq_false stop) trivial trivial Run.refl

/-- Induct on the unread suffix. At its end the last branch has already
fallen through, so no extra load at `free` is needed. -/
private theorem scan (words : At (Isa.upd s.mem 75 22) p src) (clean : 0 ∉ src)
    (endPtr : p + src.length = s.regs R.free + n) (room : s.regs R.free + n + 1 < 2497152) :
    Run (if p < s.regs R.free + n then B.check_import else B.import_done) (checking s n p)
      B.import_done (checking s n (s.regs R.free + n)) [] := by
  induction src generalizing p with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at endPtr
    rw [endPtr,ite_eq_right (Nat.lt_irrefl _)]
    exact Run.refl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp words
    rw [List.mem_cons] at clean
    obtain ⟨nz,rest⟩ := not_or.mp clean
    rw [List.length_cons] at endPtr
    have inside : p < s.regs R.free + n := by omega
    rw [ite_eq_left inside]
    have one := advance inside room (fun zero => nz (zero.symm.trans head))
    exact one.thenSilent (ih tail rest (by omega))

private def appended (s : St) (n : Nat) :=
  let last := s.regs R.free + n
  setReg (store (checking s n last) last 0) R.free (last + 1)

private theorem finish (low : 400000 ≤ s.regs R.free) (room : s.regs R.free + n + 1 < 2497152) :
    Run B.import_done (checking s n (s.regs R.free + n))
      (if s.regs R.start < s.regs R.last then B.request else B.resolve) (appended s n) [] := by
  have off : s.regs R.free + n ≠ 9999 := by omega
  have wr : s.regs R.free + n < 33554432 := by omega
  have inc : s.regs R.free + n + 1 < 2^64 := by omega
  refine Run.store off trivial trivial wr (Run.assign ⟨trivial,trivial,inc⟩ ?_)
  split
  · rename_i more
    exact Run.yes (l := .request) (decide_eq_true more) trivial trivial Run.refl
  · rename_i stop
    exact Run.no (decide_eq_false stop) trivial trivial (Run.jump (l := .resolve) Run.refl)

structure Pushed (s : St) (reply : RAM) (src : Cells) (t : St) : Prop where
  continuation : Run B.after_202 (serve s reply)
    (if s.regs R.start < s.regs R.last then B.request else B.resolve) t []
  memory : t.mem = Isa.upd (Isa.upd reply 75 22) (s.regs R.free + src.length) 0
  status : t.mem 75 = 22
  body : At t.mem (s.regs R.free) (src ++ [0])
  free : t.regs R.free = s.regs R.free + src.length + 1
  left : t.regs R.left = s.regs R.left - src.length
  n : t.regs R.n = src.length
  p : t.regs R.p = s.regs R.free + src.length
  regs : ∀ a, a ≠ R.free → a ≠ R.left → a ≠ R.n → a ≠ R.p → t.regs a = s.regs a

theorem Pushed.kept {reply : RAM} (r : Pushed s reply src t) (i : Nat) (diag : i ≠ 75)
    (term : i ≠ s.regs R.free + src.length) : t.mem i = reply i := by
  rw [r.memory,Isa.upd,ite_eq_right term,Isa.upd,ite_eq_right diag]

theorem Receipt.push {e : Inputs} {name : Cells} {dir : Path} {fs : List File} {world : Directory}
    {regs : Fin 21 → Nat} {wr : WriteReplies} {f : HostedFile.St} {es : List Event}
    (r : Receipt s e name dir fs world src regs wr f es) : ∃ t, Pushed s f.mem src t := by
  let u := serve s f.mem
  have low : 400000 ≤ u.regs R.free := r.input.low
  have room : u.regs R.free + src.length + 1 < 2497152 := r.bounds.2
  have pass : u.mem 50005 = 1 := congrArg HostedFile.Report.pass r.fileReport
  have actual : u.mem 50006 = src.length := congrArg HostedFile.Report.actual r.fileReport
  have pos := List.length_pos_iff.mpr r.nonempty
  have words : At (Isa.upd u.mem 75 22) (u.regs R.free) src :=
    At_upd_out r.payload (.inl (show 75 < u.regs R.free by omega))
  have loop := scan words r.noNul rfl room
  rw [ite_eq_left (show u.regs R.free < u.regs R.free + src.length by omega)] at loop
  have checked := (header pass actual (Nat.ne_of_gt pos) room).thenSilent loop
  refine ⟨appended u src.length,checked.thenSilent (finish low room),rfl,?_,At_snoc words 0,
    rfl,rfl,rfl,rfl,?_⟩
  · exact (ite_eq_right (show 75 ≠ u.regs R.free + src.length by omega)).trans rfl
  · intro a hf hl hn hp
    simp only [appended,checking,u,setReg,store,HostPort.serve,HostPort.setReg,HostPort.store,
      hf,hl,hn,hp,ite_false]

end FormLang.Stage2.HostedCompile.SiblingFile
