import FormLang.Stage2.HostedCompileJobsRun

/-! Slot 23, `compile.form` lines 243–301. From a source plan and the
actual module service reply, the ELF caller produces the normalized
program copies, counted wire span, and the corresponding control words.
No premise about downstream checks, memory cleanliness, or a nonempty
program is needed. -/
namespace FormLang.Stage2.HostedCompile.Jobs
open ProofGate (From Files)
open ProofSource (Plan)
open ProofDriver (RAM wire write write_out write_at write_preserves)
open ProofJobs (Cells)
open SelfHost SelfHost.Stage1

variable {files : Files} {p : Plan} {s : St}

/-- All stores, using the same contiguous writes as the proof driver. -/
theorem result_mem (p : Plan) (s : St) :
    (result p s).mem =
      let js := wire p.emit.jobs
      let m := Isa.upd (Isa.upd s.mem 75 32) 12004 p.n
      let m := write (write m 800000 p.source.program) 3500000 p.source.program
      let m := Isa.upd (Isa.upd m 12013 p.source.program.length) 12000 1000000
      Isa.upd (Isa.upd (write m 1000000 js) 12001 (1000000 + js.length)) 75 34 := rfl

private theorem keep {m : RAM} {a n : Nat} {text js : Cells} (data : At m a text)
    (above : 12013 < a) (apart : a + text.length ≤ 1000000 ∨ 1000000 + js.length ≤ a) :
    let h := Isa.upd (Isa.upd m 12013 n) 12000 1000000
    At (Isa.upd (Isa.upd (write h 1000000 js) 12001 (1000000 + js.length)) 75 34) a text := by
  apply At_upd_out _ (.inl (by omega))
  apply At_upd_out _ (.inl (by omega))
  apply write_preserves _ apart
  exact At_upd_out (At_upd_out data (.inl above)) (.inl (by omega))

private theorem frame (p : Plan) (s : St) (a : Nat)
    (off : a ≠ 75) (lo : a ≠ 12000) (hi : a ≠ 12001) (num : a ≠ 12004) (len : a ≠ 12013)
    (prog : a < 800000 ∨ 800000 + p.source.program.length ≤ a)
    (jobs : a < 1000000 ∨ 1000000 + (wire p.emit.jobs).length ≤ a)
    (text : a < 3500000 ∨ 3500000 + p.source.program.length ≤ a) :
    (result p s).mem a = s.mem a := by
  simp only [result_mem,upd_apply,off,lo,hi,num,len,ite_false,write_out jobs,write_out text,write_out prog]

theorem copied (b : Bounds p) (input : Input p s) : Copied p s (result p s) := by
  have cap := b.program
  have total := b.total
  rw [size] at total
  refine ⟨?_,?_,?_,?_,rfl,?_,?_,rfl,?_,frame p s,rfl,rfl,rfl,rfl,rfl,
    input.base,input.serial,input.kind,rfl,rfl,?_⟩
  · rw [result_mem]
    apply keep _ (by decide) (.inl (by omega))
    exact write_preserves write_at (.inl (by omega))
  · rw [result_mem]
    exact keep write_at (by decide) (.inr (by omega))
  · rw [result_mem]
    exact At_upd_out (At_upd_out write_at (.inl (by decide))) (.inl (by decide))
  · rw [result_mem]
    exact (write_out (.inl (by decide : 12000 < 1000000))).trans rfl
  · rw [result_mem]
    refine (write_out (.inl (by decide : 12004 < 1000000))).trans ?_
    refine (write_out (.inl (by decide : 12004 < 3500000))).trans ?_
    exact (write_out (.inl (by decide : 12004 < 800000))).trans rfl
  · rw [result_mem]
    exact (write_out (.inl (by decide : 12013 < 1000000))).trans rfl
  · apply At_frame input.bytes
    intro a lo _
    exact frame p s a (by omega) (by omega) (by omega) (by omega) (by omega)
      (.inr (by omega)) (.inr (by omega)) (.inr (by omega))
  · intro r hc hw hp hn hq
    exact Eq.trans (ite_eq_right hq) (Eq.trans (ite_eq_right hp) (Eq.trans (ite_eq_right hn)
      (Eq.trans (ite_eq_right hw) (ite_eq_right hc))))

/-- Including proof-only input: no command is issued on either exit. -/
theorem run (src : From true files p) (input : Input p s) :
    ∃ t, Run B.after_242 s (if p.source.program = [] then B.halt else B.language) t [] ∧
      Copied p s t :=
  ⟨result p s,path (bounds src) input,copied (bounds src) input⟩

theorem language (src : From true files p) (input : Input p s) (more : p.source.program ≠ []) :
    ∃ t, Run B.after_242 s B.language t [] ∧ Copied p s t := by
  simpa only [ite_eq_right more] using run src input

theorem refuse (src : From true files p) (input : Input p s) (empty : p.source.program = []) :
    ∃ t, Run B.after_242 s B.halt t [] ∧ Copied p s t := by
  simpa only [ite_eq_left empty] using run src input

end FormLang.Stage2.HostedCompile.Jobs
