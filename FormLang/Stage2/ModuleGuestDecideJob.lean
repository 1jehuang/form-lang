import FormLang.Stage2.ModuleGuestDecideHeader
import FormLang.Stage2.ModuleGuestJob
import FormLang.Stage2.ModuleGuestRawLogic

/-! The imported-specialization guard, preliminary capacity check and
exact name copy precede the first attempt to parse a dependency. Keep
the not-yet-published name and the unclassified logic arguments intact. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Decision
variable {s t u : St} {prior : List Decl} {line n body goal args : Cells} {d : Decl}
  {src : Source} {xs : List Bound} {x : Bound} {p : Logic} {r : Rule}

theorem before {pc : Cursor} (reg : Registered Trie.api prior d s t) (path : Run B.row s pc t)
    (bad : Blocked pc t) : Blocked B.row s :=
  bad.before path (reg.frame _ (by unfold Apart; decide)) (reg.frame _ (by unfold Apart; decide))

theorem room (data : SourceData d t) : Blocked B.job t ∨
    (t.regs R.mode ≠ 1 ∧ t.regs R.out + d.line.length + d.name.length + 3 ≤ 2097152) := by
  by_cases mode : t.regs R.mode = 1
  · exact .inl (Blocked.bad_import.same (.yes (decide_eq_true mode) .refl) rfl)
  by_cases ok : t.regs R.out + d.line.length + d.name.length + 3 ≤ 2097152
  · exact .inr ⟨mode,ok⟩
  have full : t.regs R.out + t.regs R.stop - t.regs R.line + t.mem 5004 - t.mem 5003 + 3 > 2097152 := by
    rw [data.stop,data.link]; omega
  exact .inl (Blocked.bounds.same (.no (decide_eq_false mode) (.yes (decide_eq_true full) .refl)) rfl)

private theorem keep (o : Output s t line) (data : RawLogic goal args s) (hi : t.regs R.out ≤ 2097152) :
    RawLogic goal args t := by
  have lo := data.lo; have split := data.split; have before := data.hi
  have tgt : t.regs R.target = s.regs R.target := o.regs _ (by decide) (by decide)
  have cut : t.regs R.split = s.regs R.split := o.regs _ (by decide) (by decide)
  have pf : t.regs R.proof = s.regs R.proof := o.regs _ (by decide) (by decide)
  have stop : t.regs R.stop = s.regs R.stop := o.regs _ (by decide) (by decide)
  exact ⟨by rw [tgt]; exact At_frame data.goalAt (fun _ _ _ => o.frame (by omega)),data.nonempty,
    by rwa [tgt],by rw [cut,tgt,split],by rw [cut,pf]; exact before,
    by rw [pf]; exact At_frame data.data (fun _ _ _ => o.frame (by omega)),by rw [pf,stop,data.stop]⟩

structure AtUses (prior : List Decl) (d : Decl) (goal args : Cells) (s u : St) : Prop where
  run : Run B.job s B.uses_start u
  marked : Trie.Marked prior d.name (u.regs R.name) u
  raw : RawLogic goal args u
  limit : u.regs R.stop ≤ 9286433
  pos : 1048576 ≤ u.regs R.out
  bound : u.regs R.out ≤ 2097152
  out : u.regs R.out = s.regs R.out + d.name.length + 2
  status : u.mem 524286 = s.mem 524286
  size : u.mem 524287 = s.mem 524287

theorem uses_start (reg : Registered Trie.api prior d s t) (tag : t.regs R.kind = 4)
    (raw : RawLogic goal args t) (lo : 1048576 ≤ t.regs R.out) (mode : t.regs R.mode ≠ 1)
    (room : t.regs R.out + d.line.length + d.name.length + 3 ≤ 2097152) :
    ∃ u, AtUses prior d goal args t u := by
  obtain ⟨u,path,a,_⟩ := DirectJob.header reg.data mode lo room tag
  rw [ite_eq_left (by rfl : (4 : Nat) = 4)] at path
  have out := a.out
  simp only [heading,List.length_cons,List.length_append,List.length_nil] at out
  have hi : u.regs R.out ≤ 2097152 := by omega
  have name : u.regs R.name = t.regs R.name := a.regs _ (by decide) (by decide)
  have stop : u.regs R.stop = t.regs R.stop := a.regs _ (by decide) (by decide)
  exact ⟨u,path,by rw [name]; exact Trie.api.marked_frame reg.marked (a.table lo hi),
    keep a raw hi,by rw [stop]; exact reg.data.hi,by omega,hi,by omega,
    a.frame (by omega),a.frame (by omega)⟩

end Decision
end FormLang.Stage2.ModuleGuest
