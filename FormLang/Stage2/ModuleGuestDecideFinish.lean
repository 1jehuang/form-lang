import FormLang.Stage2.ModuleGuestDecideBands
import FormLang.Stage2.ModuleGuestGather

/-! From successful declaration passes recover the plan itself, including
all wire-format and scope conditions. If the final term record does not
fit, the suffix really takes the capacity edge without publishing bytes. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Decision
variable {s t u : St} {prior : List Decl} {line n body goal args : Cells} {d : Decl}
  {src : Source} {xs : List Bound} {x : Bound} {p : Logic} {r : Rule}
variable {ls rest : List Cells} {ys : List Bound} {imp root : Cells}
variable {files : List ProofImports.File} {v z : St} {pc : Cursor}

def assembled (root : Cells) (xs ys : List Bound) : Plan :=
  ⟨⟨(shell root).body,xs.map Bound.decl,ys.map Bound.decl⟩,xs ++ ys⟩

theorem parsed (span : spanOK true imp root = true) (prog : (shell root).programOK = true)
    (left : raw xs = rows imp) (right : raw ys = locals root)
    (imports : ∀ d ∈ xs.map Bound.decl, importOK d = true)
    (book : RowBook (shell root) (xs ++ ys)) :
    Parsed true imp root (assembled root xs ys).source := by
  have cover : (assembled root xs ys).source.decls = (xs ++ ys).map Bound.decl :=
    (List.map_append ..).symm
  refine ⟨span,?_,left.symm,?_,List.all_eq_true.mp List.all_takeWhile,by rw [cover]; exact book.parsed⟩
  · rw [Source.valid,cover]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨prog,List.all_eq_true.mpr imports⟩,
      decide_eq_true book.unique⟩
  · rw [partition,←right]; rfl

theorem full (stage : Stage Trie.api src xs s)
    (over : 1048576 < (Plan.mk src xs).emit.bytes.length) : Blocked B.finish s := by
  rw [published,List.length_append] at over
  have limit := stage.cap.out
  have nonempty : terms xs ≠ [] := by
    intro empty
    rw [empty] at over
    change 1048576 < (sent src xs).length + 0 at over
    omega
  rw [group_record nonempty] at over
  simp only [List.length_cons,List.length_append,List.length_nil] at over
  have pos := List.length_pos_iff.mpr (stage.joined.nonempty nonempty).1
  have names : s.regs R.names ≠ 2100000 := by rw [stage.joined.namesPtr]; omega
  have fail : s.regs R.out + s.regs R.names - 2100000 + s.regs R.terms - 2900000 + 3 > 2097152 := by
    rw [stage.stream.out,stage.joined.namesPtr,stage.joined.termsPtr]; omega
  exact Blocked.bounds.same (.no (decide_eq_false names) (.yes (decide_eq_true fail) .refl)) rfl

theorem plan (span : spanOK true imp root = true) (sum : imp.length + root.length < 786432)
    (a : Entered imp root s t) (b : Traversed (shell root) [] (rows imp) t u xs)
    (c : Traversed (shell root) xs (locals root) v z ys) :
    Blocked B.finish z ∨ Planned true imp root (assembled root xs ys) := by
  let p := assembled root xs ys
  by_cases fit : p.emit.bytes.length ≤ 1048576
  · have ok := parsed span a.prog b.text c.text (b.imports a.mode) c.book
    have scopeProof : Scoped [] p.source.decls p.assigned := by
      rw [show p.source.decls = (xs ++ ys).map Bound.decl from (List.map_append ..).symm]
      exact c.book.scope
    exact .inr ⟨ok,scopeProof,c.book.room,wire_valid ok scopeProof sum fit c.book.cap⟩
  exact .inl (full c.stage (Nat.lt_of_not_ge fit))

/-- Accumulate a real refusal starting at the entry frame, not just a
contradiction with a successful source interpretation. -/
def Failed (s : St) : Prop :=
  ∃ t, Run B.entry s B.halt t ∧ 1 ≤ t.mem 524286 ∧ t.mem 524286 ≤ 5 ∧ t.mem 524287 = 0

theorem failed (path : Run B.entry s pc t) (pending : Pending t) (stop : Blocked pc t) : Failed s := by
  obtain ⟨_,run,result⟩ := stop pending
  exact ⟨_,path.trans run,result⟩

theorem carry (h : Pending s) (start : Stage Trie.api src xs s) (keep : RowFrame s t) : Pending t :=
  h.move (keep.low start (by decide) (by unfold Apart; decide))
    (keep.low start (by decide) (by unfold Apart; decide))

theorem both (input : Input imp root s) (res : ProofImports.Resolved true files imp root)
    (span : spanOK true imp root = true) (a : Entered imp root s t) :
    Failed s ∨ ∃ p, Planned true imp root p := by
  rcases traverse (imports input res span a) a.stage RowBook.nil with bad | ⟨u,xs,b⟩
  · exact .inl (failed a.run a.pending bad)
  obtain ⟨v,step,start,frame,mode,line⟩ := b.stage.switchToLocals (b.mode.trans a.mode)
  have ptr := line.trans (b.frame.low a.stage (by decide) (by unfold Apart; decide))
  have fr := b.frame.trans frame
  have data := localBand input res span a fr start b.text mode ptr
  have path := a.run.trans (b.run.trans step)
  have pending := carry a.pending a.stage fr
  rcases traverse data start b.book with bad | ⟨z,ys,c⟩
  · exact .inl (failed path pending bad)
  rcases plan span res.spare a b c with bad | planned
  · have run := path.trans (c.run.trans (finish_locals (c.mode.trans mode)))
    exact .inl (failed run (carry pending start c.frame) bad)
  exact .inr ⟨_,planned⟩

end Decision
end FormLang.Stage2.ModuleGuest
