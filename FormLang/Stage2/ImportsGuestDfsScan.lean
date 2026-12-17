import FormLang.Stage2.ImportsGuestDfsState
import FormLang.Stage2.ImportsGuestLine

/-! Join the actual line scanner to trie interning and the DFS stack.
References before a later malformed import are still visited. A returned
parent uses the exact stored suffix, with continuation state reset. -/
namespace FormLang.Stage2.ImportsGuest.Dfs
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie

variable {files : List File} {stack : Stack} {st : State} {name src key rest body : Cells}
  {d e : Dict} {s t u : St} {refs : List Cells} {bad : Bool}

theorem Scan.savedSuffix (a : Scan files name stack st src d s) (r : Line.Reference s t src key rest) :
    Active files name stack st d t ∧ Written t (emit st.done) ∧
    TextAt t.mem (t.mem (sp stack + 1)) rest := by
  have bounds := a.bounds
  have bank := a.toBank.frame (t := t) r.mode r.limit r.heap (r.same _ (by omega))
    (r.same _ (by omega)) (fun _ _ => r.same _ (by omega))
  refine ⟨a.toActive.frame bank (.refl d) r.sp r.requests ?_ ?_ ?_,a.out.frame r.out ?_,?_⟩
  · exact fun _ _ _ => r.same _ (by omega)
  · exact fun _ _ _ => r.same _ (by omega)
  · exact fun _ _ _ => r.same _ (by omega)
  · exact fun _ _ _ => r.same _ (by omega)
  · rw [←a.top]
    have := a.text.lower; have := a.text.upper; have := r.gap; have := r.stop
    have := r.start; have := r.resume
    exact ⟨by omega,by omega,r.text⟩

theorem Scan.intern (a : Scan files name stack st src d s) (r : Line.Reference s t src key rest)
    (valid : identifier key = true) :
    ∃ e u, Run B.intern t B.lookup u ∧ Lookup files name stack st key rest e u := by
  obtain ⟨old,w,suffix⟩ := a.savedSuffix r
  have start := r.start
  have p := r.p
  have stop := r.stop
  have gap := r.gap
  have endp := r.resume
  have high := a.text.upper
  have low := a.text.lower
  have limit := old.limit
  have ne : key ≠ [] := by rintro rfl; contradiction
  obtain ⟨e,u,run,b,loc⟩ := Trie.intern (s := t) (name := key) old.db.trie p.symm
    (by omega) limit (by omega) (by omega) (by rw [p]; exact r.span)
    (r.name_bytes a.input) ne (.inr valid)
  have finish : u.regs R.p = u.regs R.stop := by rw [b.p,b.stop,p,stop]
  have last := end_ref (by rw [b.p,b.limit]; omega) finish
  have active := old.advance loc.inv b
  have output : Written u (emit st.done) := w.frame b.out (fun i lo hi =>
    b.same i (by have := a.room.out; have := r.out; omega) (by omega))
  have text : TextAt u.mem (u.mem (sp stack + 1)) rest := by
    have := a.top; have := a.bounds
    rw [b.same _ (by omega) (by omega)]
    exact suffix.frame (fun _ _ _ => b.same _ (by omega) (by omega))
  have available := a.room
  have cost := r.cost
  have space : Room u (fuel files name stack st.done rest + 1) := by
    obtain ⟨out,queue,heap⟩ := available
    unfold fuel at *
    refine ⟨?_,?_,?_⟩
    · rw [b.out,r.out]; omega
    · rw [b.requests,r.requests]; omega
    · have := b.growth; have := r.heap; omega
  have small : Room u (fuel files name stack st.done rest) := by
    obtain ⟨out,req,heap⟩ := space; exact ⟨by omega,by omega,by omega⟩
  refine ⟨e,u,run.trans last,⟨active,r.bytes,text,output,small⟩,loc.present,loc.name,
    by rw [b.start]; omega,by rw [b.stop,b.start,stop],by rw [b.stop]; omega,?_,valid,space,?_⟩
  · rw [b.start]; exact At_frame r.span fun _ _ _ => b.same _ (by omega) (by omega)
  · rw [b.requests,r.requests]
    have := available.requests
    unfold fuel at this ⊢; omega

theorem Scan.reference (a : Scan files name stack st src d s)
    (parsed : parse src = ⟨key :: refs,body,bad⟩) :
    ∃ e t rest, Run B.next_line s B.lookup t ∧ Lookup files name stack st key rest e t ∧
      parse rest = ⟨refs,body,bad⟩ := by
  obtain ⟨u,suffix,line,r,eq⟩ := Line.reference a.input parsed
  have valid := (parse_clean a.bytes).2
  rw [parsed] at valid
  obtain ⟨e,t,path,lookup⟩ := a.intern r (valid _ (.head _))
  exact ⟨e,t,_,line.trans path,lookup,eq⟩

theorem Scan.bodyRoom (a : Scan files name stack st src d s) (parsed : parse src = ⟨refs,body,bad⟩) :
    s.regs R.out + body.length + 1 ≤ 1850000 := by
  have len := parse_bounds src
  rw [parsed] at len
  change body.length + refs.length ≤ src.length at len
  have := a.room.out
  unfold fuel at this; omega

private theorem written_length (i j : Nat) (body : Cells) :
    (Line.written i j body).length ≤ body.length + 1 := by
  unfold Line.written
  split
  · simp
  split
  · exact Nat.le_refl _
  split <;> simp

theorem Scan.locals (a : Scan files name stack st src d s) (parsed : parse src = ⟨[],body,false⟩) :
    ∃ t, Run B.next_line s B.done t ∧ Done files name stack st body d t := by
  obtain ⟨t,run,b⟩ := Line.cuts.locals a.input parsed (a.bodyRoom parsed)
  have length := written_length (s.regs R.sp) (s.regs R.out) body
  have size := parse_bounds src
  rw [parsed] at size
  change body.length + 0 ≤ src.length at size
  have room : Room t (later files name stack st.done) := by
    obtain ⟨out,req,heap⟩ := a.room
    unfold fuel at *
    exact ⟨by rw [b.out]; omega,by rw [b.requests]; omega,by rw [b.heap]; omega⟩
  have first := a.out.out
  have last := room.out
  have bounds := a.bounds
  have bank := a.toBank.frame (t := t) b.mode b.limit b.heap (b.same _ (.inl (by omega)))
    (b.same _ (.inl (by omega))) (fun _ _ => b.same _ (.inr (by omega)))
  have active : Active files name stack st d t := a.toActive.frame bank (.refl d) b.sp b.requests
    (fun _ _ _ => b.same _ (.inl (by omega))) (fun _ _ _ => b.same _ (.inr (by omega)))
    (fun _ _ _ => b.same _ (.inr (by omega)))
  have w := a.out.append b.out (fun _ _ lo => b.same _ (.inl lo)) b.text
  rw [a.top,first] at w
  exact ⟨t,run,active,b.pending,w,room⟩

theorem Resume.run (a : Resume files name stack st src d s) :
    ∃ t, Run B.resume s B.next_line t ∧ Scan files name stack st src d t := by
  let t := setReg (setReg s R.p (s.mem (s.regs R.sp + 1))) R.pending 0
  have path : Run B.resume s B.next_line t := Run.assign (Run.jump (l := .begin_file)
    (Run.assign (Run.label Run.refl)))
  have active : Active files name stack st d t :=
    ⟨⟨a.db,a.marks,a.mode,a.limit,a.unpublished⟩,⟨a.queue.data,a.queue.cursor,a.queue.bound⟩,
      a.depth,a.top,a.saved,a.live,a.node⟩
  refine ⟨t,path,active,a.bytes,?_,rfl,⟨a.out.data,a.out.out⟩,a.room.out,a.room.requests,a.room.heap⟩
  change TextAt s.mem (s.mem (s.regs R.sp + 1)) src
  rw [a.top]; exact a.text

end FormLang.Stage2.ImportsGuest.Dfs
