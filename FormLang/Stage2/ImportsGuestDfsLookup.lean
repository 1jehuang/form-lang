import FormLang.Stage2.ImportsGuestDfsVisit

/-! Decision order at `lookup`: active cycle, previously finished,
capacity, then source presence. In particular an edge to a completed
file is legal even when the stack is already full. -/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports Trie

def B.checkDepth : Cursor := B.lookup.drop 2
def B.checkFile : Cursor := B.lookup.drop 3

namespace Dfs
variable {files : List File} {stack : Stack} {st : State} {name src key rest : Cells}
  {d : Dict} {s : St}

theorem Lookup.flag (a : Lookup files name stack st key rest d s) :
    s.mem (s.regs R.node + 4) = stamps (path name stack) st key := by
  rw [a.cursor,←field.eq (m := s.mem) (k := 4) a.found,a.marks]

theorem Lookup.cycle (a : Lookup files name stack st key rest d s) (hit : key ∈ path name stack) :
    Run B.lookup s B.cycle s := by
  have one : s.mem (s.regs R.node + 4) = 1 := by rw [a.flag,stamps,ite_eq_left hit]
  exact Run.yes (l := .cycle) (decide_eq_true one) Run.refl

theorem Lookup.skip (a : Lookup files name stack st key rest d s) (outside : key ∉ path name stack)
    (seen : key ∈ stems st.done ∨ key ∈ st.missing) :
    ∃ t, Run B.lookup s B.next_line t ∧ Scan files name stack st rest d t := by
  have two : s.mem (s.regs R.node + 4) = 2 := by
    rw [a.flag,stamps,ite_eq_right outside,ite_eq_left seen]
  obtain ⟨t,run,b⟩ := a.toResume.run
  exact ⟨t,Run.no (decide_eq_false (show s.mem (s.regs R.node + 4) ≠ 1 by omega))
    (Run.yes (l := .resume) (decide_eq_true two) run),b⟩

theorem Lookup.new (a : Lookup files name stack st key rest d s) (outside : key ∉ path name stack)
    (fresh : ¬(key ∈ stems st.done ∨ key ∈ st.missing)) : Run B.lookup s B.checkDepth s := by
  have zero : s.mem (s.regs R.node + 4) = 0 := by
    rw [a.flag,stamps,ite_eq_right outside,ite_eq_right fresh]
  exact Run.no (decide_eq_false (show s.mem (s.regs R.node + 4) ≠ 1 by omega))
    (Run.no (decide_eq_false (show s.mem (s.regs R.node + 4) ≠ 2 by omega)) Run.refl)

theorem Lookup.deep (a : Lookup files name stack st key rest d s) (full : stack.length = 63) :
    Run B.checkDepth s B.deep s := by
  have eq : s.regs R.sp = 5128 := by rw [a.top,sp,full]
  exact Run.yes (l := .deep) (decide_eq_true eq) Run.refl

theorem Lookup.roomLeft (a : Lookup files name stack st key rest d s) (space : stack.length < 63) :
    Run B.checkDepth s B.checkFile s := by
  have ne : s.regs R.sp ≠ 5128 := by rw [a.top,sp]; omega
  exact Run.no (decide_eq_false ne) Run.refl

theorem Lookup.absent (a : Lookup files name stack st key rest d s) (miss : files.lookup key = none) :
    Run B.checkFile s B.missing s := by
  have absent : key ∉ stems files := by
    intro hit
    obtain ⟨f,mem,keyEq⟩ := List.mem_map.mp hit
    exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp miss f mem) keyEq.symm
  have zero : s.mem (s.regs R.node + 3) = 0 := by
    rw [a.cursor,←field.eq (m := s.mem) (k := 3) a.found]; exact a.db.absent _ absent
  exact Run.yes (l := .missing) (decide_eq_true zero) Run.refl

theorem Lookup.child (a : Lookup files name stack st key rest d s) (ok : Snapshot true files)
    (outside : key ∉ path name stack) (fresh : key ∉ stems st.done) (space : stack.length < 63)
    (file : (key,src) ∈ files) :
    ∃ t, Run B.checkFile s B.next_line t ∧ Scan files key ((name,rest) :: stack) st src d t := by
  have nonzero : s.mem (s.regs R.node + 3) ≠ 0 := by
    rw [a.cursor]
    have bound : 2700000 ≤ s.mem (d key + 3) := (a.db.source file).lower
    omega
  let t := setReg s R.sp (s.regs R.sp + 2)
  have move : Run B.checkFile s B.visit t := Run.no (decide_eq_false nonzero)
    (Run.assign (Run.jump (l := .visit) Run.refl))
  have saved : Saved d t.mem ((name,rest) :: stack) := ⟨a.saved,a.live,a.node,a.text,a.bytes⟩
  have bank : Bank files (stems ((name,rest) :: stack)) st d t :=
    ⟨a.db,a.marks,a.mode,a.limit,a.unpublished⟩
  have room : Room t (fuel files key ((name,rest) :: stack) st.done src) := by
    rw [child_cost ok.unique file outside fresh]
    exact ⟨a.descend.out,a.descend.requests,a.descend.heap⟩
  obtain ⟨enter,b⟩ := visit (stack := (name,rest) :: stack) bank
    ⟨a.queue.data,a.queue.cursor,a.queue.bound⟩ (by rw [List.length_cons]; omega)
    (by rw [sp_cons,←a.top]; rfl) saved file a.cursor (ok.bytes _ file).2 ⟨a.out.data,a.out.out⟩ room
  exact ⟨_,move.trans enter,b⟩

end Dfs
end FormLang.Stage2.ImportsGuest
