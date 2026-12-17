import FormLang.Stage2.ModuleGuestTermBuffers

/-! Actual `term` branch. Both buffers receive an LF on every declaration
except the first. The name and source spans are read from their original
locations. The imported `@` check runs inside the line copy. -/
namespace FormLang.Stage2.ModuleGuest.Term
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t : St} {ds : List Decl} {d : Decl}

def delimiter (ds : List Decl) : Cells := if ds = [] then [] else [10]

theorem extra_eq (ds : List Decl) (cs : Cells) : extra ds cs = delimiter ds ++ cs := by
  unfold extra delimiter; split <;> rfl

private def pad (s : St) : St :=
  let t := setReg (store s (s.regs R.names) 10) R.names (s.regs R.names + 1)
  setReg (store t (s.regs R.terms) 10) R.terms (s.regs R.terms + 1)

private theorem pad_added (sep : s.regs R.names < s.regs R.terms) : Added s (pad s) [10] [10] := by
  refine ⟨At_cons.mpr ⟨?_,At_nil _ _⟩,At_cons.mpr ⟨?_,At_nil _ _⟩,rfl,rfl,?_,?_⟩
  · change Isa.upd (Isa.upd s.mem (s.regs R.names) 10) (s.regs R.terms) 10 (s.regs R.names) = 10
    rw [upd_apply,ite_eq_right (Nat.ne_of_lt sep),upd_apply,ite_eq_left rfl]
  · simp [pad,setReg,store]
  · intro i a b _; simp [pad,store,setReg,a,b]
  · intro i a b
    change i < s.regs R.names ∨ s.regs R.names + 1 ≤ i at a
    change i < s.regs R.terms ∨ s.regs R.terms + 1 ≤ i at b
    simp only [pad,store,setReg,Isa.upd]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

private theorem start (buf : Joined ds s) (sep : s.regs R.names < s.regs R.terms) :
    ∃ t, Run B.term s B.copy_name t ∧ Added s t (delimiter ds) (delimiter ds) ∧
      t.regs R.p = t.mem 5003 := by
  by_cases empty : ds = []
  · have no : s.regs R.names = 2100000 := by rw [buf.namesPtr,empty]; rfl
    let t := setReg s R.p (s.mem 5003)
    rw [delimiter,ite_eq_left empty]
    exact ⟨t,.yes (decide_eq_true no) (.assign (.label .refl)),(Added.refl s).setP _,rfl⟩
  · have len := List.length_pos_iff.mpr (buf.nonempty empty).1
    have more : s.regs R.names ≠ 2100000 := by rw [buf.namesPtr]; omega
    let t := setReg (pad s) R.p ((pad s).mem 5003)
    rw [delimiter,ite_eq_right empty]
    have path : Run B.term s B.copy_name t :=
      .no (decide_eq_false more) (.store (.assign (.store (.assign (.label (.assign (.label .refl)))))))
    exact ⟨t,path,(pad_added sep).setP _,rfl⟩

/-- Common prefix before the first term byte is checked, even for a refused import. -/
theorem copy_name (buf : Joined ds s) (data : SourceData d s)
    (ns : (namesText (ds ++ [d])).length ≤ 786432) (ts : (lines (ds ++ [d])).length ≤ 786432) :
    ∃ t, Run B.term s B.copy_term t ∧ Added s t (extra ds d.name) (delimiter ds) ∧
      t.regs R.p = t.regs R.line := by
  rw [names_snoc,extra_eq,List.length_append,List.length_append] at ns
  rw [lines_snoc,extra_eq,List.length_append,List.length_append] at ts
  have n := buf.namesPtr; have m := buf.termsPtr
  obtain ⟨u,path,a,p⟩ := start buf (by omega)
  have un := a.n; have um := a.m
  have src := a.data data (by omega) (by omega) (by omega)
  have words : At u.mem (u.regs R.p) d.name := by rw [p]; exact src.name
  have link : u.regs R.p + d.name.length = u.mem 5004 := by rw [p,src.link]
  have low := src.start
  obtain ⟨v,out⟩ := Copy.run .name (s := u) words data.name_ne link
    (by change 5004 < u.regs R.names; omega)
    (by change u.regs R.names + d.name.length ≤ u.regs R.p; omega) (by intro h; contradiction)
  have b := Added.of_name out
  have vn := b.n
  have c := a.append b (by omega)
  rw [List.append_nil,←extra_eq] at c
  let t := setReg v R.p (v.regs R.line)
  have step : Run B.term_text v B.copy_term t := .assign (.label .refl)
  exact ⟨t,path.trans (out.run.trans step),c.setP _,rfl⟩

theorem run (buf : Joined ds s) (data : SourceData d s)
    (ns : (namesText (ds ++ [d])).length ≤ 786432) (ts : (lines (ds ++ [d])).length ≤ 786432)
    (imported : s.regs R.mode = 1 → 64 ∉ d.line) :
    ∃ t, Run B.term s B.next t ∧ Added s t (extra ds d.name) (extra ds d.line) := by
  obtain ⟨u,path,a,p⟩ := copy_name buf data ns ts
  rw [names_snoc,List.length_append] at ns
  rw [lines_snoc,extra_eq,List.length_append,List.length_append] at ts
  have n := buf.namesPtr; have m := buf.termsPtr; have un := a.n; have um := a.m
  have src := a.data data (by omega) (by omega) (by omega)
  have low := src.first
  have words : At u.mem (u.regs R.p) d.line := by rw [p]; exact src.line
  have stop : u.regs R.p + d.line.length = u.regs R.stop := by rw [p,src.stop]
  have mode : u.regs R.mode = s.regs R.mode := a.regs _ (by decide) (by decide) (by decide)
  obtain ⟨t,out⟩ := Copy.run .text (s := u) words data.line_ne stop
    (by change 5004 < u.regs R.terms; omega)
    (by change u.regs R.terms + d.line.length ≤ u.regs R.p; omega)
    (fun _ eq => imported (mode.symm.trans eq))
  have b := Added.of_text out
  have tn : t.regs R.names = u.regs R.names := b.n
  have c := a.append b (by omega)
  rw [List.append_nil,←extra_eq] at c
  exact ⟨t,path.trans out.run,c⟩

end FormLang.Stage2.ModuleGuest.Term
