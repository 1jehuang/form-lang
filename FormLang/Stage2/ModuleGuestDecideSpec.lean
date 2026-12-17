import FormLang.Stage2.ModuleGuestDecideJob
import FormLang.Stage2.ModuleGuestDecideBook
import FormLang.Stage2.ModuleGuestDecideWire
import FormLang.Stage2.ModuleGuestDecideTerm

/-! From one more declaration to the budget and framing obligations of
`process`. The prefix, not a hypothetical successful full source, pays
for the new name and for both buffers. No subsequent row is inspected. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Decision
variable {s t u : St} {prior : List Decl} {line n body goal args : Cells} {d : Decl}
  {src : Source} {xs : List Bound} {x : Bound} {p : Logic} {r : Rule}

def raw (xs : List Bound) := (xs.map Bound.decl).map Decl.line

def Space (xs : List Bound) (line : Cells) :=
  ([10].intercalate (raw xs ++ [line])).length ≤ 786432

theorem Space.heap (h : Space xs line) (book : RowBook src xs) :
    nameSize (previous xs) + line.length ≤ 786432 := by
  rw [previous,nameSize_reverse]
  have bound := nameSize_le book.parsed
  unfold lines at bound
  change nameSize _ ≤ ([10].intercalate (raw xs)).length at bound
  unfold Space at h
  by_cases empty : raw xs = []
  · rw [empty] at h bound
    simp only [List.nil_append,List.intercalate_singleton,List.intercalate_nil,List.length_nil] at h bound
    omega
  rw [join_append empty (by simp),List.length_append,List.length_cons,List.intercalate_singleton] at h
  omega

theorem Space.buffers (h : Space xs d.line) (book : RowBook src xs) (ok : read d.line = some d)
    (gs : List Cells) :
    (namesText (terms (xs ++ [⟨d,gs⟩]))).length ≤ 786432 ∧
    (lines (terms (xs ++ [⟨d,gs⟩]))).length ≤ 786432 := by
  have declared : ∀ a ∈ (xs ++ [Bound.mk d gs]).map Bound.decl, read a.line = some a := by
    rw [List.map_append,List.forall_mem_append]
    exact ⟨book.parsed,by simpa using ok⟩
  have len : (lines ((xs ++ [Bound.mk d gs]).map Bound.decl)).length ≤ 786432 := by
    rw [lines,List.map_append,List.map_append]
    exact h
  obtain ⟨left,right⟩ := terms_le declared
  exact ⟨Nat.le_trans left (Nat.le_trans right len),Nat.le_trans right len⟩

/-- The non-term branch can only be taken on a local line. Both the old
length test and the expanded payload reservation have already succeeded. -/
theorem special (book : RowBook src xs) (cap : Capacity src xs)
    (parsed : read x.decl.line = some x.decl)
    (clean : ∀ c ∈ x.decl.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127)
    (fresh : x.decl.name ∉ (previous xs).map Decl.name)
    (heap : nameSize (previous xs) + x.decl.line.length ≤ 786432)
    (short : x.decl.line.length ≤ 131072)
    (deps : Resolved (previous xs) x.decl.rule x.premises)
    (limit : ∀ p, x.decl.rule = .logic p → (p.payload x.premises).length ≤ 262144)
    (room : (sent src xs).length + x.decl.line.length + x.decl.name.length + 3 ≤ 1048576)
    {j : Job} (hit : x.special = some j)
    (size : (sent src xs).length + (ProofDriver.wire [j]).length ≤ 1048576) :
    RowSpec src xs x := by
  obtain ⟨sentEq,termsEq⟩ := sent_special (xs := xs) (src := src) hit
  have bytes := Wire.resolved_chars (fun d h => book.parsed d (List.mem_reverse.mp h))
    (fun d h => book.clean d (List.mem_reverse.mp h)) deps
  refine ⟨parsed,clean,fresh,by have := name_shorter parsed; omega,deps,?_,fun _ _ => room,
    special_valid parsed clean short bytes limit⟩
  exact ⟨by rw [sentEq,List.length_append]; exact size,
    by rw [termsEq]; exact cap.names,by rw [termsEq]; exact cap.terms⟩

/-- A successful local row gives the same specification as the existing
planner-based proof. Consumption by the real row code is separate. -/
def Next (src : Source) (xs : List Bound) (line : Cells) (s : St) : Prop :=
  ∃ x, x.decl.line = line ∧ RowSpec src xs x ∧
    (s.regs R.mode = 1 → x.decl.rule = .term ∧ 64 ∉ x.decl.line)

theorem term (info : Opened (previous xs) line n body s t) (book : RowBook src xs)
    (start : Stage Trie.api src xs s) (space : Space xs line)
    (parsed : read line = some ⟨n,line,.term⟩) (path : Run B.row s B.term u)
    (reg : Registered Trie.api (previous xs) ⟨n,line,.term⟩ s u) :
    Blocked B.row s ∨ Next src xs line s := by
  let d := Decl.mk n line .term
  let x := Bound.mk d []
  have eq : x.decl.rule = .term := rfl
  obtain ⟨sentEq,termsEq⟩ := sent_term (xs := xs) (src := src) eq
  obtain ⟨ns,ts⟩ := space.buffers (d := d) book parsed []
  by_cases ok : s.regs R.mode = 1 → 64 ∉ line
  · have cap : Capacity src (xs ++ [x]) :=
      ⟨by rw [sentEq]; exact start.cap.out,ns,ts⟩
    have size : nameSize (previous xs) + n.length ≤ 786432 := by
      have := info.heap; have := info.span.1; omega
    exact .inr ⟨x,rfl,⟨parsed,info.row.clean,info.fresh,size,rfl,cap,
      (fun _ hit => by cases hit),fun _ hit => by cases hit⟩,fun mode => ⟨rfl,ok mode⟩⟩
  have mode : s.regs R.mode = 1 := Classical.byContradiction fun h => ok fun a => False.elim (h a)
  have bad : 64 ∈ line := Classical.byContradiction fun h => ok fun _ => h
  change (namesText (terms (xs ++ [x]))).length ≤ _ at ns
  change (lines (terms (xs ++ [x]))).length ≤ _ at ts
  rw [termsEq] at ns ts
  exact .inl (before reg path (Term.blocked (reg.preserve start).2 reg.data ns ts
    (reg.mode.trans mode) bad))

end Decision
end FormLang.Stage2.ModuleGuest
