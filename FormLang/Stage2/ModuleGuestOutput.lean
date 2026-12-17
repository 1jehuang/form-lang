import FormLang.Stage2.ModuleGuestStage
import FormLang.Stage2.ModuleGuestCopy

/-! Consecutive output writes. Only the two moving cursors may change.
The same RAM argument applies to direct specialized jobs and to the final
copy of the shared term job. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure Output (s t : St) (xs : Cells) : Prop where
  wrote : Wrote s t (s.regs R.out) xs
  out : t.regs R.out = s.regs R.out + xs.length
  regs : ∀ i, i ≠ R.p → i ≠ R.out → t.regs i = s.regs i

namespace Output
variable {s t u : St} {xs ys : Cells} {p : Logic}

def put (s : St) (v : Nat) : St := setReg (store s (s.regs R.out) v) R.out (s.regs R.out + 1)

theorem one (s : St) (v : Nat) : Output s (put s v) [v] := by
  refine ⟨Wrote.one rfl,rfl,?_⟩
  intro i _ h; simp [put,setReg,store,h]

theorem setP (out : Output s t xs) (a : Nat) : Output s (setReg t R.p a) xs := by
  refine ⟨⟨out.wrote.data,out.wrote.frame⟩,out.out,?_⟩
  intro i no h; simp [setReg,no,out.regs i no h]

theorem nil (s : St) : Output s s [] := ⟨Wrote.nil rfl,rfl,fun _ _ _ => rfl⟩

theorem append (a : Output s t xs) (b : Output t u ys) : Output s u (xs ++ ys) :=
  ⟨a.wrote.append b.wrote a.out,by rw [b.out,a.out,List.length_append,Nat.add_assoc],
    fun i h k => (b.regs i h k).trans (a.regs i h k)⟩

theorem of_copy {c : Copy} (done : Copy.Done c xs s t) (src : c.src = R.p) (dst : c.dst = R.out) :
    Output s t xs := by
  have w := done.wrote; have o := done.dest; have r := done.regs
  rw [dst] at w o
  rw [src,dst] at r
  exact ⟨w,o,r⟩

theorem frame (o : Output s t xs) {i : Nat} (off : i < s.regs R.out ∨ t.regs R.out ≤ i) :
    t.mem i = s.mem i := o.wrote.frame i (by rw [←o.out]; exact off)

theorem row (o : Output s t xs) : RowFrame s t :=
  ⟨by rw [o.out]; omega,Nat.le_of_eq (o.regs R.names (by decide) (by decide)).symm,
    Nat.le_of_eq (o.regs R.terms (by decide) (by decide)).symm,fun _ _ h _ _ => o.frame h⟩

theorem table (o : Output s t xs) (lo : 1048576 ≤ s.regs R.out) (hi : t.regs R.out ≤ 2097152) :
    TableFrame s t := o.wrote.table (o.regs _ (by decide) (by decide)) (by omega)
      (by rw [←o.out]; omega)

theorem logic (o : Output s t xs) (data : LogicSlice p s) (hi : t.regs R.out ≤ 2097152) :
    LogicSlice p t := by
  have lo := data.lo; have split := data.split; have before := data.hi
  have tgt : t.regs R.target = s.regs R.target := o.regs _ (by decide) (by decide)
  have cut : t.regs R.split = s.regs R.split := o.regs _ (by decide) (by decide)
  have pf : t.regs R.proof = s.regs R.proof := o.regs _ (by decide) (by decide)
  have stop : t.regs R.stop = s.regs R.stop := o.regs _ (by decide) (by decide)
  obtain ⟨args,script,len,uses⟩ := data.script
  exact ⟨by rw [tgt]; exact At_frame data.goal (fun _ _ _ => o.frame (by omega)),data.nonempty,
    by rw [tgt]; exact lo,by rw [cut,tgt,split],by rw [cut,pf]; exact before,
    args,by rw [pf]; exact At_frame script (fun _ _ _ => o.frame (by omega)),by rw [pf,stop,len],uses⟩

end Output
end FormLang.Stage2.ModuleGuest
