import FormLang.Stage2.LogicParserGuestBounds
import FormLang.Stage2.LogicParserGuestFetched
import FormLang.Stage2.LogicFormulaGuest

/-!
# The checked slot-12 lexical and syntactic boundary

On every successful path both strict token streams and the accepted
`LogicSource.parse` are recovered from the actual staged bytes. No clean
tape or successful lexical, formula, interning or tactic check is assumed.
`B.parsed` is before erasure and specialization, not publication. Its
suffix in `Success.source` is a path to the *same* observed final state.
-/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes Tokens pack ident)
open LogicLedger (Statement admissible)
open LogicCheck (Tactic)
open SelfHost (At)
open ProofDriver ProofJobs
open Tactics (reset)

/-- Keep the same dictionary through both lexical scans, all tactic writes,
and (for induction) all three physical formula passes. -/
structure Assembled (s p : St) (goal script : Bytes) (claim : Statement)
    (ind : Option Nat) (steps : List Tactic) : Prop where
  phases : ∃ r t a gs ts f,
    Scripted s r t goal script a (gs.map Raw.good) ts ind steps ∧
    Run B.begin_frame t B.parsed p ∧ LogicSource.Formula 129 .outer .loose gs claim [] ∧
    Climb.Output a p f claim ind steps
  allowed : ∀ k, ind = some k → admissible k claim = true

variable {s p u : St} {goal script : Bytes} {claim : Statement} {ind : Option Nat}
  {steps : List Tactic} {bs : Artifact.Bytes} {h : RAM} {io : Ports} {j : Job}

namespace Assembled
variable (built : Assembled s p goal script claim ind steps)
include built

theorem run : Run B.entry s B.parsed p := by
  obtain ⟨_,_,_,_,_,_,front,body,_,_⟩ := built.phases
  exact front.run.trans body

theorem parse : LogicSource.parse goal script = some (claim,ind,pack steps) := by
  obtain ⟨_,_,_,_,_,_,front,_,formula,_⟩ := built.phases
  exact front.parse rfl formula built.allowed

/-- Both tapes agree with the strict lexer. The address comparison for any
pair of occurrences, including across the LF, is exactly identity of their
untruncated `LogicSource.ident` values. -/
theorem tapes : ∃ r a gs ts, Lexed s r goal script a (gs.map Raw.good) (ts.map Raw.good) ∧
    LogicSource.lex goal = some gs ∧ LogicSource.lex script = some ts ∧
    ∀ v w, .name v ∈ gs ++ ts → .name w ∈ gs ++ ts → (a v = a w ↔ ident v = ident w) := by
  obtain ⟨r,_,a,gs,ts,_,front,_,_,_⟩ := built.phases
  refine ⟨r,a,gs,ts,front.lexed,front.goal_lex.mpr rfl,front.script_lex,?_⟩
  have streams := front.lexed.streams
  have live {w} (hit : .name w ∈ gs ++ ts) : a w ≠ 0 := by
    have mem := List.mem_map_of_mem (f := Raw.good) hit
    rw [List.map_append] at mem
    exact streams.valid _ mem
  intro v w hv hw
  exact (streams.dict.inj (live hv) (live hw)).trans
    (LogicSource.ident_inj (streams.dict.id (live hv)) (streams.dict.id (live hw))).symm

end Assembled

/-- The entire front end, including the guest's resource rejection paths.
The two alternatives need not be exclusive: later table creation may fail. -/
theorem assemble_or_reject {text : Cells} (data : At s.mem 524288 (text ++ [0]))
    (cap : text.length ≤ 262144) (nz : 0 ∉ text) :
    Failed B.entry s ∨ ∃ goal script p claim ind steps, text = goal ++ 10 :: script ∧
      Assembled s p goal script claim ind steps := by
  rcases front_outcome data cap nz with bad | ⟨g,sc,r,t,a,gs,ts,i,steps,eq,_,_,front⟩
  · exact .inl bad
  rcases front.prepared.formula_or_reject front.lexed.streams with
    bad | ⟨xs,claim,p,f,body,strict,formula,legal,out⟩
  · exact .inl (bad.before front.run)
  rw [strict] at front
  exact .inr ⟨g,sc,p,claim,i,steps,eq,⟨r,t,a,xs,ts,f,front,body,formula,out⟩,legal⟩

/-- Exact statement and all script words from a bounded packet, retaining
physical evidence for the subsequent specialization and publication loops. -/
theorem Success.source (ok : Success B.entry s u)
    (data : At s.mem 524288 ((goal ++ 10 :: script) ++ [0]))
    (bound : goal.length + 1 + script.length ≤ 262144) (nz : 0 ∉ goal ++ 10 :: script) :
    ∃ p claim ind steps, Assembled s p goal script claim ind steps ∧ Success B.parsed p u := by
  obtain ⟨r,t,a,gs,ts,i,steps,front,more⟩ := ok.lexer_tactics data bound nz
  obtain ⟨xs,claim,p,f,body,strict,formula,legal,out,rest⟩ :=
    front.prepared.formula_success front.lexed.streams more
  rw [strict] at front
  exact ⟨p,claim,i,steps,⟨⟨r,t,a,xs,ts,f,front,body,formula,out⟩,legal⟩,rest⟩

/-- In particular, an invalid numeric token or an unused character cannot
be silently accepted in either stream. This includes empty or extra lines. -/
theorem Success.strict (ok : Success B.entry s u)
    (data : At s.mem 524288 ((goal ++ 10 :: script) ++ [0]))
    (bound : goal.length + 1 + script.length ≤ 262144) (nz : 0 ∉ goal ++ 10 :: script) :
    ∃ r a gs ts, Run B.entry s B.streams (reset r) ∧ Success B.streams (reset r) u ∧
      Streams (reset r) a (gs.map Raw.good) (ts.map Raw.good) ∧
      LogicSource.lex goal = some gs ∧ LogicSource.lex script = some ts ∧
      ∀ v w, .name v ∈ gs ++ ts → .name w ∈ gs ++ ts → (a v = a w ↔ ident v = ident w) := by
  obtain ⟨_,_,_,_,built,_⟩ := ok.source data bound nz
  obtain ⟨r,a,gs,ts,lexed,g,sc,ids⟩ := built.tapes
  exact ⟨r,a,gs,ts,lexed.run,ok.after lexed.run,lexed.streams,g,sc,ids⟩

theorem Fetched.source {s u : Isa.MSt} (call : Fetched bs h io j s u)
    (verified : LinuxSeed.verify bs = true) (kind : j.kind = 4)
    (valid : j.valid (large (h 12012)) = true) (pre : precheck h io j = 0)
    (layout : j.text = goal ++ 10 :: script) :
    ∃ p claim ind steps, Assembled (NamedScalar.view 23 s) p goal script claim ind steps ∧
      Success B.parsed p (NamedScalar.view 23 u) := by
  obtain ⟨input,ok⟩ := call.success verified kind pre
  obtain ⟨bound,nz⟩ := packet_bounds kind valid
  rw [layout] at input bound nz
  rw [List.length_append,List.length_cons] at bound
  exact ok.source input (by omega) nz

/-- A successful return really parsed this job generator's expansion,
without assuming any relationship to the unexpanded declaration yet. -/
theorem Fetched.parse_expanded {s u : Isa.MSt} {q : ProofSource.Logic} {name : Cells}
    {premises : List Cells} (call : Fetched bs h io ⟨4,[name],q.payload premises⟩ s u)
    (verified : LinuxSeed.verify bs = true)
    (valid : Job.valid (large (h 12012)) ⟨4,[name],q.payload premises⟩ = true)
    (pre : precheck h io ⟨4,[name],q.payload premises⟩ = 0) :
    ∃ p claim ind steps, LogicSource.parse (q.statement premises) (q.script premises) =
      some (claim,ind,pack steps) ∧
      Assembled (NamedScalar.view 23 s) p (q.statement premises) (q.script premises) claim ind steps ∧
      Success B.parsed p (NamedScalar.view 23 u) := by
  obtain ⟨p,x,i,ts,built,more⟩ := call.source (goal := q.statement premises) (script := q.script premises)
    verified rfl valid pre rfl
  exact ⟨p,x,i,ts,built.parse,built,more⟩

end FormLang.Stage2.LogicParserGuest
