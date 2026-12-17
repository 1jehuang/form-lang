import FormLang.Stage2.ImportsGuestIndexStep

/-!
# Large snapshot to the `sys` test

Every pointer in the dictionary is established by executing the shipped
source from entry. The only initial RAM specified is the selector and
the complete snapshot frame, including its final zero. In particular
the heap, stack, registers, result buffers and flags may be dirty.
-/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie

structure Indexed (root : File) (files : List File) (d : Dict) (s : St) : Prop where
  db : Directory files d (s.regs R.heap) s.mem
  marks : field d s.mem 4 = fun _ => 0
  rootNode : s.regs R.root = d root.1
  cursor : s.regs R.p = s.mem (d root.1 + 3)
  start : s.regs R.start = s.regs R.p
  kind : s.regs R.kind = 0
  out : s.regs R.out = 1048576
  limit : s.regs R.limit = 4797152
  unpublished : s.mem 524287 = 0
  charge : s.regs R.heap + 5 * raw files ≤ 15285760

variable {s : St} {d : Dict} {root f : File} {seen fs : List File}

namespace Index

private def setup (s : St) : St :=
  let t := store (store (store s 524286 5) 524287 0) 5000 0
  let t := setReg (setReg (setReg (setReg t R.heap 4800000) R.p 524288) R.limit 917504) R.budget 131072
  let t := setReg (setReg (setReg t R.p 2700000) R.limit 4797152) R.budget 786432
  setReg (setReg t R.raw 0) R.mode 0

private theorem entry (large : s.mem 524284 = 524288) : Run B.entry s B.stem (setup s) := by
  iterate 3 refine Run.store ?_
  iterate 4 refine Run.assign ?_
  refine Run.no (decide_eq_false (fun ne => ne large)) ?_
  iterate 3 refine Run.assign ?_
  exact Run.label (Run.assign (Run.assign (Run.label Run.refl)))

theorem initial (ok : Snapshot true (f :: fs)) (input : Input s (f :: fs)) :
    ∃ t, Run B.entry s B.stem t ∧ Loaded f [] (f :: fs) (fun _ => 0) t := by
  have bound : (frame (f :: fs)).length ≤ 2097152 := ok.span
  refine ⟨_,entry input.large,.init rfl,rfl,.inl ⟨rfl,rfl⟩,Nat.le_refl _,?_,?_,rfl,rfl,rfl,rfl,?_⟩
  · change 2700000 + _ ≤ 4797152; omega
  · change At (setup s).mem 2700000 _
    exact At_upd_out (At_upd_out (At_upd_out input.frame (.inl (by decide)))
      (.inl (by decide))) (.inl (by decide))
  · exact Nat.le_refl _

private theorem next (a : Loaded root seen (f :: fs) d s)
    (ok : Snapshot true (seen ++ f :: fs)) : Run B.more s B.stem s := by
  have member : f ∈ seen ++ f :: fs := List.mem_append_right _ (.head _)
  have size := (ok.sizes f member).1
  have bytes := (ok.bytes f member).1
  have data : At s.mem (s.regs R.p) (f.1 ++ 0 :: (f.2 ++ 0 :: frame fs)) := by
    simpa [frame] using a.data
  have ne : s.mem (s.regs R.p) ≠ 0 := by
    cases h : f.1 with
    | nil => rw [h] at size; contradiction
    | cons c cs =>
      rw [h] at data bytes
      rw [(At_cons.mp data).1]; exact fun eq => bytes.no_nul (eq ▸ List.mem_cons_self ..)
  exact Run.yes (l := .stem) (decide_eq_true ne) Run.refl

private theorem last (a : Loaded root seen [] d s) :
    ∃ t, Run B.more s B.sys t ∧ Indexed root seen d t := by
  have zero : s.mem (s.regs R.p) = 0 := (At_cons.mp a.data).1
  have found : s.regs R.root = d root.1 := by
    rcases a.phase with ⟨_,bad⟩ | later
    · contradiction
    · exact later.2.2
  let p := s.mem (s.regs R.root + 3)
  let t := setReg (setReg (setReg (setReg s R.out 1048576) R.p p) R.start p) R.kind 0
  have path : Run B.more s B.sys t := Run.no (decide_eq_false (fun ne => ne zero))
    (Run.assign (Run.assign (Run.assign (Run.assign (Run.label Run.refl)))))
  refine ⟨t,path,a.db,a.marks,found,?_,rfl,rfl,rfl,a.limit,a.unpublished,?_⟩
  · change s.mem (s.regs R.root + 3) = s.mem _
    rw [found]
  · change s.regs R.heap + 5 * raw seen ≤ 15285760
    have := a.charge; have := a.upper; have := a.count; omega

theorem remaining (a : Loaded root seen fs d s) (ok : Snapshot true (seen ++ fs)) :
    ∃ e t, Run B.more s B.sys t ∧ Indexed root (seen ++ fs) e t := by
  induction fs generalizing s d seen with
  | nil =>
    obtain ⟨t,run,ready⟩ := last a
    exact ⟨d,t,run,by rw [List.append_nil]; exact ready⟩
  | cons f fs ih =>
    obtain ⟨e,u,step,b⟩ := a.step ok
    obtain ⟨g,t,tail,ready⟩ := ih b (by simpa using ok)
    exact ⟨g,t,(next a ok).trans (step.trans tail),by simpa using ready⟩

end Index

theorem index (ok : Snapshot true (f :: fs)) (input : Input s (f :: fs)) :
    ∃ d t, Run B.entry s B.sys t ∧ Indexed f (f :: fs) d t := by
  obtain ⟨u,init,a⟩ := Index.initial ok input
  obtain ⟨d,v,first,b⟩ := a.step ok
  obtain ⟨e,t,rest,done⟩ := Index.remaining b ok
  exact ⟨e,t,init.trans (first.trans rest),done⟩

end FormLang.Stage2.ImportsGuest
