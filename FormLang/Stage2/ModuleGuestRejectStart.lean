import FormLang.Stage2.ModuleGuestRoot
import FormLang.Stage2.ModuleGuestTrie
import FormLang.Stage2.ModuleGuestRule
import FormLang.Stage2.ModuleGuestSpan
import FormLang.Stage2.ModuleGuestSection

/-! Entry paths for diagnostics where parsing or scope resolution fails.
Neither a successful source plan nor any post-state is supplied. In these
paths the root has no program, so the tentative bytes are exactly `[1,0]`.
They never become a published output on error. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

def Untouched (a : Nat) := (a < 5000 ∨ 5007 < a) ∧ (a < 524285 ∨ 524287 < a) ∧
  (a < 1048576 ∨ 8500000 ≤ a)

structure Diagnostic (code count : Nat) (s t : St) : Prop where
  run : Run B.entry s B.halt t
  error : t.mem 524286 = code
  n : t.mem 524285 = count
  size : t.mem 524287 = 0
  frame : ∀ a, Untouched a → t.mem a = s.mem a

namespace Reject
variable {s t u : St} {imp root line : Cells} {mode : Nat}

def blank : Source := ⟨[],[],[]⟩

structure Start (mode : Nat) (s t : St) : Prop where
  run : Run B.entry s B.row t
  phase : t.regs R.mode = mode
  stage : Stage Trie.api blank [] t
  size : t.mem 524287 = 0
  frame : ∀ a, Untouched a → t.mem a = s.mem a

theorem Start.high (h : Start mode s t) {a : Nat} (lo : 8500000 ≤ a) : t.mem a = s.mem a :=
  h.frame a (by unfold Untouched; omega)

private structure Cut (s t : St) : Prop where
  run : Run B.row s B.program t
  mem : t.mem = s.mem
  cut : t.regs R.cut = t.regs R.root
  line : t.regs R.line = s.regs R.line
  kind : t.regs R.kind = s.regs R.kind
  heap : t.regs R.heap = s.regs R.heap
  names : t.regs R.names = s.regs R.names
  terms : t.regs R.terms = s.regs R.terms

private theorem empty (r : RootInput imp [] s) : ∃ t, Cut s t := by
  have zero : s.mem (s.regs R.line) = 0 := by rw [r.line]; exact (At_cons.mp r.data).1
  have no : s.regs R.mode ≠ 1 := by rw [r.mode]; decide
  have no' : s.regs R.mode ≠ 2 := by rw [r.mode]; decide
  let t := setReg s R.cut (s.regs R.end)
  have path : Run B.row s B.program t := .yes (decide_eq_true zero)
    (.no (decide_eq_false no) (.no (decide_eq_false no') (.assign (.jump .refl))))
  exact ⟨t,path,rfl,r.stop.trans r.rootPtr.symm,rfl,rfl,rfl,rfl,rfl⟩

private theorem declaration (r : RootInput [] line s) (ok : Root.Clean line)
    (decl : ProofSource.declaration line = true) : ∃ t, Cut s t := by
  have ne : line ≠ [] := by rintro rfl; contradiction
  obtain ⟨u,row⟩ := Root.row (s := s) ok (.inr rfl) (.inl ne) (by rw [r.line]; exact r.data)
  have zero := row.stable.mode.trans r.mode
  have cut : u.regs R.line = u.regs R.root := by rw [row.linePtr,row.stable.root,r.line,r.rootPtr]
  let t := setReg u R.cut (u.regs R.line)
  have step : Run B.declaration u B.program t := .no (decide_eq_false (not_not_intro zero))
    (.assign (.yes (decide_eq_true cut) .refl))
  exact ⟨t,row.run.trans ((Root.declared row decl).1.trans step),row.mem,cut,row.linePtr,
    row.kind,row.stable.heap,row.stable.names,row.stable.terms⟩

private def enter (s : St) : St :=
  let t := setReg (setReg (store s 1048576 (s.regs R.kind)) R.out 1048577) R.p (s.regs R.root)
  let t := setReg (store t 1048577 0) R.out (1048577 + 1)
  let t := store t 5002 (s.regs R.line)
  setReg (setReg t R.line (s.mem 5006)) R.mode 1

private theorem entry (init : Span.Ready imp root s t) (cut : Cut t u) :
    Start 1 s (enter u) ∧ (enter u).regs R.line = 8500000 ∧ (enter u).mem 5002 = rootBase imp := by
  have path : Run B.program u B.row (enter u) :=
    .yes (decide_eq_true cut.cut) (.store (.assign (.assign (.label
      (.yes (decide_eq_true cut.cut.symm) (.store (.assign (.store (.assign (.assign (.jump .refl)))))))))))
  have heap := cut.heap.trans init.heap
  have kind := cut.kind.trans init.kind
  have data : At (enter u).mem 1048576 [1,0] := At_cons.mpr ⟨kind,At_cons.mpr ⟨rfl,At_nil _ _⟩⟩
  have frame (a : Nat) (off : Untouched a) : (enter u).mem a = s.mem a := by
    unfold Untouched at off
    simp only [enter,store,setReg,Isa.upd]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),cut.mem]
    exact init.frame _ off.1 off.2.1
  have stage : Stage Trie.api blank [] (enter u) := by
    have base : u.mem 5000 = 0 := by rw [cut.mem,init.empty]
    have count : u.mem 524285 = 0 := by rw [cut.mem,init.count]
    exact ⟨Trie.api.init base heap,count,⟨data,rfl⟩,
      ⟨At_nil _ _,cut.names.trans init.names,At_nil _ _,cut.terms.trans init.terms,
        fun h => False.elim (h rfl)⟩,⟨by decide,by decide,by decide⟩⟩
  have status : u.mem 524287 = 0 := by rw [cut.mem,init.length]
  exact ⟨⟨init.run.trans (cut.run.trans path),rfl,stage,status,frame⟩,
    (congrFun cut.mem _).trans init.base,cut.line.trans init.line⟩

theorem imports (input : Input imp [] s) (span : spanOK true imp [] = true) :
    ∃ t, Start 1 s t ∧ t.regs R.line = 8500000 ∧ At t.mem 8500000 (imp ++ [0]) := by
  obtain ⟨v,init⟩ := Span.ready input span
  obtain ⟨u,cut⟩ := empty init.toRootInput
  obtain ⟨start,addr,_⟩ := entry init cut
  obtain ⟨part,rest⟩ := At_append.mp input.data
  have data : At s.mem 8500000 (imp ++ [0]) :=
    At_append.mpr ⟨part,At_cons.mpr ⟨(At_cons.mp rest).1,At_nil _ _⟩⟩
  exact ⟨_,start,addr,At_frame data (fun _ lo _ => start.high lo)⟩

theorem locals (input : Input [] line s) (span : spanOK true [] line = true) (ok : Root.Clean line)
    (decl : ProofSource.declaration line = true) :
    ∃ t, Start 2 s t ∧ t.regs R.line = 8500001 ∧ At t.mem 8500001 (line ++ [0]) := by
  obtain ⟨v,init⟩ := Span.ready input span
  obtain ⟨u,cut⟩ := declaration init.toRootInput ok decl
  obtain ⟨start,addr,saved⟩ := entry init cut
  have zero : (enter u).mem ((enter u).regs R.line) = 0 := by
    rw [addr,start.high (by decide)]; exact (At_cons.mp input.data).1
  let t := setReg (setReg (enter u) R.line ((enter u).mem 5002)) R.mode 2
  have step : Run B.row (enter u) B.row t := .yes (decide_eq_true zero)
    (.yes (decide_eq_true start.phase) (.assign (.assign (.jump .refl))))
  have next : Start 2 s t := ⟨start.run.trans step,rfl,start.stage.move rfl rfl rfl rfl rfl,
    start.size,start.frame⟩
  exact ⟨t,next,saved,At_frame (At_cons.mp input.data).2 (fun _ lo _ => next.high (by omega))⟩

theorem clean {xs : Cells} (allowed : xs.all ProofSource.allowed = true) (nl : 10 ∉ xs) :
    Root.Clean xs := by
  intro c h
  have := of_decide_eq_true (List.all_eq_true.mp allowed c h)
  exact ⟨by omega,fun eq => nl (eq ▸ h),by omega⟩

end Reject
end FormLang.Stage2.ModuleGuest
