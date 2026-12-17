import FormLang.Stage2.ModuleGuestMemory

/-! `copy_code` is pre-tested: empty programs and all trailing LF bytes
are transported by the same path. The language byte and NUL have their
own stores. No destination data are assumed. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t : St} {xs : Cells} {src : Source}

private structure Copied (xs : Cells) (s t : St) : Prop where
  run : Run B.copy_code s B.imported t
  wrote : Wrote s t (s.regs R.out) xs
  out : t.regs R.out = s.regs R.out + xs.length
  regs : ∀ i, i ≠ R.p → i ≠ R.out → t.regs i = s.regs i

private theorem copyCode (data : At s.mem (s.regs R.p) xs)
    (stop : s.regs R.p + xs.length = s.regs R.cut) (sep : s.regs R.out + xs.length ≤ s.regs R.p) :
    ∃ t, Copied xs s t := by
  induction xs generalizing s with
  | nil => exact ⟨s,.yes (decide_eq_true stop) .refl,.nil rfl,rfl,fun _ _ _ => rfl⟩
  | cons c xs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    rw [List.length_cons] at stop sep
    let u := setReg (setReg (store s (s.regs R.out) (s.mem (s.regs R.p))) R.p
      (s.regs R.p + 1)) R.out (s.regs R.out + 1)
    have path : Run B.copy_code s B.copy_code u :=
      .no (decide_eq_false (show s.regs R.p ≠ s.regs R.cut by omega))
        (.store (.assign (.assign (.jump .refl))))
    have wrote : Wrote s u (s.regs R.out) [c] := .one (by rw [←hd]; rfl)
    have p : u.regs R.p = s.regs R.p + 1 := rfl
    have out : u.regs R.out = s.regs R.out + 1 := rfl
    have limit : u.regs R.cut = s.regs R.cut := rfl
    have bytes : At u.mem (u.regs R.p) xs := by
      rw [p]; exact wrote.keep tl (.inr (by rw [List.length_singleton]; omega))
    obtain ⟨t,more⟩ := ih bytes (by rw [p,limit]; omega) (by rw [out,p]; omega)
    refine ⟨t,path.trans more.run,wrote.cons more.wrote out,?_,?_⟩
    · rw [more.out,out,List.length_cons]; omega
    · exact fun i a b => (more.regs i a b).trans (by simp [u,setReg,store,a,b])

structure Published (src : Source) (s t : St) : Prop where
  run : Run B.copy_program s (B.imported.drop 2) t
  wrote : Wrote s t 1048576 (preamble src)
  out : t.regs R.out = 1048576 + (preamble src).length
  regs : ∀ i, i ≠ R.p → i ≠ R.out → t.regs i = s.regs i

theorem publish (data : At s.mem (s.regs R.root) src.program)
    (kind : s.regs R.kind = src.language) (stop : s.regs R.root + src.program.length = s.regs R.cut)
    (sep : 1048577 + src.program.length ≤ s.regs R.root) : ∃ t, Published src s t := by
  let u := setReg (setReg (store s 1048576 (s.regs R.kind)) R.out 1048577) R.p (s.regs R.root)
  have path : Run B.copy_program s B.copy_code u := .store (.assign (.assign (.label .refl)))
  have head : Wrote s u 1048576 [src.language] := .one (by rw [←kind]; rfl)
  have bytes := head.keep data (.inr (by rw [List.length_singleton]; omega))
  obtain ⟨t,out⟩ := copyCode (s := u) bytes stop sep
  let v := setReg (store t (t.regs R.out) 0) R.out (t.regs R.out + 1)
  have nul : Wrote t v (t.regs R.out) [0] := .one rfl
  have final : Run B.imported t (B.imported.drop 2) v := .store (.assign .refl)
  refine ⟨v,path.trans (out.run.trans final),head.cons (out.wrote.append nul out.out) rfl,?_,?_⟩
  · change t.regs R.out + 1 = _
    rw [out.out,show u.regs R.out = 1048577 by rfl,preamble,List.length_cons,
      List.length_append,List.length_singleton]; omega
  · intro i a b
    have same : v.regs i = t.regs i := ite_eq_right b
    exact same.trans ((out.regs i a b).trans (by simp [u,setReg,store,a,b]))

end FormLang.Stage2.ModuleGuest.Root
