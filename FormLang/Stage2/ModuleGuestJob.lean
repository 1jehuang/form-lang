import FormLang.Stage2.ModuleGuestOutput

/-! Direct jobs are emitted as kind, original name, NUL, payload, NUL.
The shared header checks the original line size before any payload is
expanded. The affine branch copies the entire row unmodified. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ProofDriver (wire)

def heading (kind : Nat) (name : Cells) := kind :: (name ++ [0])

namespace DirectJob
variable {s t u : St} {d : Decl} {kind : Nat}

private theorem start (data : SourceData d s) (mode : s.regs R.mode ≠ 1)
    (room : s.regs R.out + d.line.length + d.name.length + 3 ≤ 2097152) :
    ∃ t, Run B.job s B.job_name t ∧ Output s t [s.regs R.kind] ∧ t.regs R.p = t.mem 5003 := by
  have ok : ¬ s.regs R.out + s.regs R.stop - s.regs R.line + s.mem 5004 - s.mem 5003 + 3 > 2097152 := by
    rw [data.stop,data.link]; omega
  let v := Output.put s (s.regs R.kind)
  let t := setReg v R.p (v.mem 5003)
  have step : Run B.job s B.job_name t :=
    .no (decide_eq_false mode) (.no (decide_eq_false ok) (.store (.assign (.assign (.label .refl)))))
  exact ⟨t,step,(Output.one s _).setP _,rfl⟩

private theorem name (data : SourceData d s) (mode : s.regs R.mode ≠ 1)
    (lo : 1048576 ≤ s.regs R.out)
    (room : s.regs R.out + d.line.length + d.name.length + 3 ≤ 2097152) :
    ∃ t, Run B.job s B.job_nul t ∧ Output s t (s.regs R.kind :: d.name) := by
  obtain ⟨v,path,a,p⟩ := start data mode room
  have out : v.regs R.out = s.regs R.out + 1 := a.out
  have start := data.start
  rw [a.frame (i := 5003) (by omega)] at p
  have words : At v.mem (v.regs R.p) d.name := by
    rw [p]; exact At_frame data.name (fun _ _ _ => a.frame (by omega))
  have bound : v.regs R.p + d.name.length = v.mem 5004 := by
    rw [p,a.frame (i := 5004) (by omega),data.link]
  obtain ⟨t,cp⟩ := Copy.run .job (s := v) words data.name_ne bound
    (by change 5004 < v.regs R.out; omega)
    (by change v.regs R.out + d.name.length ≤ v.regs R.p; omega) (by intro h; contradiction)
  exact ⟨t,path.trans cp.run,a.append (.of_copy cp rfl rfl)⟩

theorem header (data : SourceData d s) (mode : s.regs R.mode ≠ 1)
    (lo : 1048576 ≤ s.regs R.out)
    (room : s.regs R.out + d.line.length + d.name.length + 3 ≤ 2097152)
    (tag : s.regs R.kind = kind) :
    ∃ t, Run B.job s (if kind = 4 then B.uses_start else B.payload) t ∧
      Output s t (heading kind d.name) ∧ (kind ≠ 4 → t.regs R.p = s.regs R.line) := by
  obtain ⟨u,path,a⟩ := name data mode lo room
  rw [tag] at a
  have actual : u.regs R.kind = kind := (a.regs _ (by decide) (by decide)).trans tag
  have b : Output s (Output.put u 0) (heading kind d.name) := a.append (Output.one u 0)
  by_cases logic : kind = 4
  · rw [ite_eq_left logic]
    exact ⟨_,path.trans (.store (.assign (.yes (decide_eq_true (actual.trans logic)) .refl))),
      b,fun h => False.elim (h logic)⟩
  · rw [ite_eq_right logic]
    have ne : u.regs R.kind ≠ 4 := fun eq => logic (actual.symm.trans eq)
    let t := setReg (Output.put u 0) R.p (u.regs R.line)
    have step : Run B.job_nul u B.payload t :=
      .store (.assign (.no (decide_eq_false ne) (.assign (.jump .refl))))
    exact ⟨t,path.trans step,b.setP _,fun _ => a.regs _ (by decide) (by decide)⟩

theorem affine (data : SourceData d s) (mode : s.regs R.mode ≠ 1)
    (lo : 1048576 ≤ s.regs R.out)
    (room : s.regs R.out + d.line.length + d.name.length + 3 ≤ 2097152)
    (tag : s.regs R.kind = 5) :
    ∃ t, Run B.job s B.next t ∧ Output s t (wire [⟨5,[d.name],d.line⟩]) := by
  obtain ⟨v,path,a,addr⟩ := header data mode lo room tag
  rw [ite_eq_right (by decide : (5 : Nat) ≠ 4)] at path
  have p := addr (by decide)
  have stop : v.regs R.p + d.line.length = v.regs R.stop := by
    rw [p,a.regs R.stop (by decide) (by decide),data.stop]
  have first := data.first; have out := a.out
  simp only [heading,List.length_cons,List.length_append,List.length_nil] at out
  have words : At v.mem (v.regs R.p) d.line := by
    rw [p]; exact At_frame data.line (fun _ _ _ => a.frame (by omega))
  obtain ⟨u,cp⟩ := Copy.run .payload (s := v) words data.line_ne stop
    (by change 5004 < v.regs R.out; omega)
    (by change v.regs R.out + d.line.length ≤ v.regs R.p; omega) (by intro h; contradiction)
  have close : Run B.payload_end u B.next (Output.put u 0) := .store (.assign (.jump .refl))
  rw [record]
  exact ⟨_,path.trans (cp.run.trans close),a.append ((Output.of_copy cp rfl rfl).append (Output.one u 0))⟩

end DirectJob
end FormLang.Stage2.ModuleGuest
