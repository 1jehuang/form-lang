import FormLang.Stage2.ModuleGuestOutput

/-! The final term record is absent when the names cursor is at its base.
Otherwise both joined buffers are copied in memory order with a separating
and a trailing NUL, after checking their combined space. -/
namespace FormLang.Stage2.ModuleGuest.Finish
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ProofDriver (wire)

variable {s t : St} {ds : List Decl}

private theorem name_list (buf : Joined ds s) (someTerm : ds ≠ [])
    (lo : 1048576 ≤ s.regs R.out)
    (cap : s.regs R.out + (namesText ds).length + (lines ds).length + 3 ≤ 2097152) :
    ∃ t, Run B.finish s B.emit_text t ∧ Output s t (3 :: (namesText ds ++ [0])) ∧
      t.regs R.p = 2900000 := by
  have ne := (buf.nonempty someTerm).1
  have pos := List.length_pos_iff.mpr ne
  have names : s.regs R.names ≠ 2100000 := by rw [buf.namesPtr]; omega
  have fit : ¬ s.regs R.out + s.regs R.names - 2100000 + s.regs R.terms - 2900000 + 3 > 2097152 := by
    rw [buf.namesPtr,buf.termsPtr]; omega
  let v := setReg (Output.put s 3) R.p 2100000
  have start : Run B.finish s B.emit_names v :=
    .no (decide_eq_false names) (.no (decide_eq_false fit) (.store (.assign (.assign (.label .refl)))))
  have a : Output s v [3] := (Output.one _ _).setP _
  have out : v.regs R.out = s.regs R.out + 1 := a.out
  have data : At v.mem 2100000 (namesText ds) :=
    At_frame buf.names (fun i l _ => a.frame (by omega))
  obtain ⟨u,b⟩ := Copy.run .names (s := v) data ne buf.namesPtr.symm
    (by change 5004 < v.regs R.out; omega)
    (by change v.regs R.out + (namesText ds).length ≤ 2100000; omega)
    (by intro h; contradiction)
  let t := setReg (Output.put u 0) R.p 2900000
  have stop : Run B.names_end u B.emit_text t := .store (.assign (.assign (.label .refl)))
  exact ⟨t,start.trans (b.run.trans stop),a.append
    ((Output.of_copy b rfl rfl).append ((Output.one u 0).setP _)),rfl⟩

private theorem present (buf : Joined ds s) (someTerm : ds ≠ []) (lo : 1048576 ≤ s.regs R.out)
    (cap : s.regs R.out + (namesText ds).length + (lines ds).length + 3 ≤ 2097152) :
    ∃ t, Run B.finish s B.publish t ∧ Output s t (wire (group ds)) := by
  obtain ⟨v,path,a,p⟩ := name_list buf someTerm lo cap
  have out := a.out
  simp only [List.length_cons,List.length_nil,List.length_append] at out
  have data : At v.mem (v.regs R.p) (lines ds) := by
    rw [p]; exact At_frame buf.terms fun i l _ => a.frame (by omega)
  have stop : v.regs R.p + (lines ds).length = v.regs R.terms := by
    rw [p,a.regs R.terms (by decide) (by decide),buf.termsPtr]
  obtain ⟨u,b⟩ := Copy.run .terms (s := v) data (buf.nonempty someTerm).2 stop
    (by change 5004 < v.regs R.out; omega)
    (by change v.regs R.out + (lines ds).length ≤ v.regs R.p; omega)
    (by intro h; contradiction)
  have close : Run B.text_end u B.publish (Output.put u 0) := .store (.assign (.label .refl))
  rw [group_record someTerm]
  exact ⟨_,path.trans (b.run.trans close),a.append
    ((Output.of_copy b rfl rfl).append (Output.one u 0))⟩

theorem run (buf : Joined ds s) (lo : 1048576 ≤ s.regs R.out)
    (room : s.regs R.out + (wire (group ds)).length ≤ 2097152) :
    ∃ t, Run B.finish s B.publish t ∧ Output s t (wire (group ds)) := by
  by_cases empty : ds = []
  · subst ds
    have none : s.regs R.names = 2100000 := buf.namesPtr
    exact ⟨s,.yes (decide_eq_true none) .refl,Output.nil _⟩
  rw [group_record empty] at room
  simp only [List.length_append,List.length_cons,List.length_nil] at room
  exact present buf empty lo (by omega)

def write (s : St) := store (store s 524286 0) 524287 (s.regs R.out - 1048576)

theorem publish (s : St) : Run B.publish s B.halt (write s) := .store (.store (.jump .refl))

theorem frame (s : St) (a : Nat) (off : a ≠ 524286) (size : a ≠ 524287) :
    (write s).mem a = s.mem a := by simp [write,store,off,size]

end FormLang.Stage2.ModuleGuest.Finish
