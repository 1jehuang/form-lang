import FormLang.Stage2.ProofGate
import FormLang.Stage2.ProofRealizerQuote
import FormLang.Stage2.TermModel

/-!
From source bytes to mathematical realizers, before the reductions made
by the kernel. The only global substitutions are the transparent values
of the strict prefix of the same job. No typing rule running *backwards*
through beta reduction is used. Instead, evaluation in any external
`Model D` respects reduction even on raw syntax. No existence or
nontriviality of such a model is asserted.
-/
namespace FormLang.Stage2.ProofTerms
open TermKernel TermSource
open TermQuote (Snapshot quoted)
open ProofSource (Plan Planned)

/-- The source declaration, parser row and kernel entry all have the same
zero-based term index. The two raw operands are fixed by the source trees,
not by picking arbitrary beta expansions of a successful declaration. -/
structure Realizer (large : Bool) (s : Snapshot) (p : Plan) (f : Frame) (table : List Decl)
    (i : Nat) (d : ProofSource.Decl) (r : Row) (entry : Decl) (target witness : Term) : Prop where
  position : (lines p)[i]? = some d
  parsed : f.rows[i]? = some r
  slot : table[i]? = some entry
  syntaxRow : readLine d.line = some r
  name : r.name = d.name
  kind : r.kind = entry.kind
  certified : Certified entry
  rawTarget : denote (quoted s) (((lines p).map ProofSource.Decl.name).take i)
    (table.take i) [] r.target = some target
  rawWitness : denote (quoted s) (((lines p).map ProofSource.Decl.name).take i)
    (table.take i) [] r.witness = some witness
  targetRed : Red target entry.target
  witnessRed : Red witness entry.witness
  consistent : ¬ Conv target (.pi (.sort 0) (.var 1))
  occurrence : ∀ {left j right}, r.selectors = left ++ j :: right →
    QuotedAt (mode large) s f i r left j right

/-- One final tag-3 job. Its text, heading, commit order, output length and
all indexed rows concern the *same* frame and table. -/
structure OrderedRun (large : Bool) (s : Snapshot) (p : Plan) (raw : Option Bytes)
    (f : Frame) (table : List Decl) : Prop extends Run large s (lines p) raw f table where
  order : lines p = p.source.decls.filter (fun d => d.rule == .term)
  names : f.names = (lines p).map ProofSource.Decl.name
  last : p.emit.jobs = p.assigned.filterMap ProofSource.Bound.special ++
    [⟨3,f.names,text (lines p)⟩]
  count : table.length = (lines p).length
  kinds : table.map Decl.kind = f.kinds
  atIndex : ∀ {i : Nat} {d}, (lines p)[i]? = some d → ∃ r entry target witness,
    Realizer large s p f table i d r entry target witness

universe u
variable {large : Bool} {s : Snapshot} {p : Plan} {f : Frame} {table : List Decl}
  {i : Nat} {d : ProofSource.Decl} {r : Row} {entry : Decl} {target witness : Term}
  {raw : Option Bytes} {imp root : Bytes} {D : Type u}

/-- A cut of the full source, even with interleaved non-term jobs, fixes
the exact term slot by the number of earlier term declarations. -/
theorem OrderedRun.atSource (job : OrderedRun large s p raw f table) {front tail}
    (cut : p.source.decls = front ++ d :: tail) (rule : d.rule = .term) :
    ∃ r entry target witness, Realizer large s p f table
      (front.filter (fun d => d.rule == .term)).length d r entry target witness := by
  apply job.atIndex
  rw [job.order,cut,List.filter_append,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  simp [List.filter_cons,rule]

/-- For the ordinary `Occurs` predicate, recover both the occurrence and
its earlier and later siblings. `occurrence` also accepts a particular cut
when the selector occurs more than once. -/
theorem Realizer.quote (h : Realizer large s p f table i d r entry target witness) {j : Nat}
    (occ : Occurs j r.target ∨ Occurs j r.witness) :
    ∃ left right, r.selectors = left ++ j :: right ∧ QuotedAt (mode large) s f i r left j right := by
  have mem : j ∈ r.selectors := List.mem_append.mpr (occ.imp Occurs.selector Occurs.selector)
  obtain ⟨l,r,cut⟩ := List.mem_iff_append.mp mem
  exact ⟨l,r,cut,h.occurrence cut⟩

/-- Formation at the actual level, inhabitation by the raw witness and, for
`theorem`, truth of the raw proposition in *every* environment. -/
theorem Realizer.semantic (h : Realizer large s p f table i d r entry target witness)
    (M : Model D) : M.Satisfies ⟨r.kind,entry.level,target,witness⟩ := by
  have sat := h.certified.semantic M
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun kind ρ => ?_⟩
  · simpa only [M.eval_red h.targetRed] using sat.formation ρ
  · simpa only [M.eval_red h.targetRed, M.eval_red h.witnessRed] using sat.witness ρ
  · simpa only [M.eval_red h.targetRed] using sat.truth (h.kind.symm.trans kind) ρ

/-- The source readings are independent of the environment. This follows
from closure of the checked reducts, not from an assumed scope property. -/
theorem Realizer.eval_independent (h : Realizer large s p f table i d r entry target witness)
    (M : Model D) (ρ τ : Nat → D) :
    M.eval ρ target = M.eval τ target ∧ M.eval ρ witness = M.eval τ witness := by
  simp only [M.eval_red h.targetRed, M.eval_red h.witnessRed]
  exact ⟨M.eval_closed h.certified.closed.2 ρ τ,M.eval_closed h.certified.closed.1 ρ τ⟩

/-- Apply that same source witness to any mathematical input, including
inputs not representable by a closed term. The product view is of the
*raw* target and can itself be obtained by conversion. -/
theorem Realizer.specialize (h : Realizer large s p f table i d r entry target witness)
    (M : Model D) {a b : Term} (view : Conv target (.pi a b))
    (ρ : Nat → D) (x : D) (arg : M.mem x (M.eval ρ a)) :
    M.mem (M.app (M.eval ρ witness) x) (M.eval (Model.push x ρ) b) ∧
      (r.kind = .thm → M.Holds (M.eval (Model.push x ρ) b)) := by
  have prod : Conv entry.target (.pi a b) := .trans (.symm (.red h.targetRed)) view
  rw [M.eval_red h.witnessRed]
  refine ⟨(h.certified.formation.mem_pi_iff .empty prod _).mp
    (h.certified.proof.sound .empty) x arg, ?_⟩
  intro thm
  obtain ⟨formed,proof⟩ := h.certified.theorem_typing (h.kind.symm.trans thm)
  exact proof.forall_true formed .empty prod x arg

theorem Run.realizer (run : Run large s (lines p) raw f table) (ok : Planned large imp root p)
    (pos : (lines p)[i]? = some d) :
    ∃ r entry target witness, Realizer large s p f table i d r entry target witness := by
  obtain ⟨a,e,hit,slot,line,name,kind,cert,safe,_⟩ := run.row ok pos
  obtain ⟨q,hq,meaning⟩ := run.source.snapshot run.verified hit
  cases Option.some.inj (slot.symm.trans hq)
  rw [(run.names ok).1] at meaning
  obtain ⟨A,rawA,redA⟩ := meaning.target
  obtain ⟨w,rawW,redW⟩ := meaning.witness
  exact ⟨a,e,A,w,pos,hit,slot,readLine_iff.mpr line,name,kind,cert,rawA,rawW,redA,redW,
    fun bad => safe (.trans (.symm (.red redA)) bad),fun cut => run.source.occurrence hit cut⟩

theorem Run.job (run : Run large s (lines p) raw f table) (ok : Planned large imp root p) :
    OrderedRun large s p raw f table := by
  obtain ⟨names,count⟩ := run.names ok
  refine ⟨run,ok.terms,names,?_,count,run.ordered.2.2.1,fun pos => run.realizer ok pos⟩
  change _ ++ ProofSource.group (lines p) = _
  rw [names,ProofSource.group,ite_eq_right (fun h => run.present (List.isEmpty_iff.mp h))]
  rfl

end FormLang.Stage2.ProofTerms

namespace FormLang.Stage2.ProofGate
open ProofTerms TermKernel
open ProofSource (Plan)
open TermQuote (Snapshot)

universe u
variable {large : Bool} {files : Files} {p : Plan} {s : Snapshot} {t : Transcript}

/-- A declaration from the original imports or local module to the exact
raw target and realizer, not merely some satisfiable checked table. -/
theorem Passed.realizer (pass : Passed large p s t) (src : From large files p)
    {d} (mem : d ∈ p.source.decls) (rule : d.rule = .term) :
    ∃ i f table r entry target witness, OrderedRun large s p t.terms f table ∧
      Realizer large s p f table i d r entry target witness ∧
      ∀ {D : Type u} (M : Model D), M.Satisfies ⟨r.kind,entry.level,target,witness⟩ := by
  obtain ⟨i,f,table,pos,run,_⟩ := pass.term src mem rule
  obtain ⟨_,ok⟩ := src
  have job := run.job ok
  obtain ⟨r,entry,target,witness,h⟩ := job.atIndex pos
  exact ⟨i,f,table,r,entry,target,witness,job,h,fun M => h.semantic M⟩

/-- Start with the raw file snapshot and replay decision. Empty jobs use
no action frame. Otherwise one ordered frame covers every term position. -/
theorem replay_realizers (yes : replay large files s t = true) :
    ∃ p, From large files p ∧ ProofJobs.decode large t.count t.bytes = some p.emit ∧
      s.source = p.source.program ∧ ((lines p = [] ∧ t.terms = none) ∨
        ∃ f table, OrderedRun large s p t.terms f table) := by
  obtain ⟨p,src,pass⟩ := replay_iff.mp yes
  refine ⟨p,src,(pass.wire src).1,pass.program,?_⟩
  rcases ProofTerms.check_iff.mp pass.terms with empty | ⟨f,table,run⟩
  · exact .inl empty
  obtain ⟨_,ok⟩ := src
  exact .inr ⟨f,table,run.job ok⟩

end FormLang.Stage2.ProofGate
