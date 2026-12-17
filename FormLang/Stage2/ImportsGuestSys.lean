import FormLang.Stage2.ImportsGuestSysTest
import FormLang.Stage2.ImportsGuestCopy

/-! The two root paths after complete admission. `sys` is a complete
execution through publication of the original bytes. `normal` reaches the
DFS initializer with the full checked directory and empty output. -/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie

structure Ready (root : File) (files : List File) (d : Dict) (s : St) : Prop where
  db : Directory files d (s.regs R.heap) s.mem
  marks : field d s.mem 4 = fun _ => 0
  rootNode : s.regs R.root = d root.1
  out : s.regs R.out = 1048576
  limit : s.regs R.limit = 4797152
  unpublished : s.mem 524287 = 0
  charge : s.regs R.heap + 5 * raw files ≤ 15285760

variable {s : St} {f : File} {fs : List File} {src : Cells}

theorem normal (ok : Snapshot true (f :: fs)) (input : Input s (f :: fs))
    (check : rawSys f.2 = false) : ∃ d t, Run B.entry s B.resolve t ∧ Ready f (f :: fs) d t := by
  obtain ⟨d,u,first,a⟩ := index ok input
  obtain ⟨t,scan,b,_⟩ := SysTest.root a ok
  rw [check,ite_eq_right (by decide)] at scan
  exact ⟨d,t,first.trans scan,by rw [b.heap,b.mem]; exact a.db,by rw [b.mem]; exact a.marks,
    b.root.trans a.rootNode,b.out.trans a.out,b.limit.trans a.limit,by rw [b.mem]; exact a.unpublished,
    by rw [b.heap]; exact a.charge⟩

private theorem copySys (start : TextAt s.mem (s.regs R.start) src)
    (size : 0 < src.length ∧ src.length ≤ 131072) (out : s.regs R.out = 1048576)
    (endp : s.regs R.p = s.regs R.start + src.length) (kind : s.regs R.kind ≠ 0) :
    ∃ t, Run B.sys_end s B.halt t ∧ Result t [] src := by
  let u := putZero s
  have enter : Run B.sys_end s B.copy_sys u := Run.no (decide_eq_false kind)
    (Run.store (Run.assign (Run.label Run.refl)))
  have empty : Written s [] := ⟨At_nil _ _,out⟩
  have written : Written u [0] := empty.zero
  have low : 2700000 ≤ u.regs R.start := start.lower
  have atSrc : At u.mem (u.regs R.start) src :=
    At_upd_out (At_append.mp start.text).1 (.inl (by omega))
  have apart : u.regs R.out + src.length ≤ u.regs R.start := by
    rw [written.out,List.length_singleton]; omega
  obtain ⟨v,copy,b⟩ := Copy.run (l := .copy_sys) (i := R.start) (j := R.out) (k := R.p)
    (q := B.copy_sys.drop 4) rfl (by decide) (by decide) (by decide) (List.length_pos_iff.mp size.1)
    atSrc endp apart
  have body : Written v ([0] ++ src) := written.append b.out (fun i _ lt => b.same i (.inl lt)) b.data
  obtain ⟨t,finish,result⟩ := success body
  exact ⟨t,enter.trans (copy.trans (Run.jump (l := .success) finish)),result⟩

/-- No assumption of a successful guest run, zeroed memory or initial
register values. Even a raw Sys root validates every sibling first. -/
theorem sys (ok : Snapshot true (f :: fs)) (input : Input s (f :: fs))
    (check : rawSys f.2 = true) : ∃ t, Run B.entry s B.halt t ∧ Result t [] f.2 := by
  obtain ⟨d,u,first,a⟩ := index ok input
  obtain ⟨v,scan,b,exit⟩ := SysTest.root a ok
  rw [ite_eq_left check] at scan
  obtain ⟨kind,endp⟩ := exit check
  have src : TextAt v.mem (v.regs R.start) f.2 := by
    rw [b.mem,b.start,a.start,a.cursor]; exact a.db.source (.head _)
  obtain ⟨t,copy,result⟩ := copySys src (ok.sizes _ (.head _)).2.2 (b.out.trans a.out)
    (by rw [b.start,a.start]; exact endp) kind
  exact ⟨t,first.trans (scan.trans copy),result⟩

end FormLang.Stage2.ImportsGuest
