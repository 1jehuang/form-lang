import FormLang.Stage2.LogicParserGuestPacket
import FormLang.Stage2.LogicTacticGuest
import FormLang.Stage2.LogicSource

/-!
# Slot 12: from the actual packet through script translation

`Success.lexer_tactics` and `Fetched.lexer_tactics` do not ask for lexical
success, tactic syntax, token contents or a chosen parser path. `Scripted`
retains the very same states, physical arrays and dictionary for the next
pass. A raw goal can still contain a deferred error. `Scripted.parse` takes
the *goal consumer's* grammar, consumption and ledger facts, not a parser
check, checker verdict or assumption about the eventual frame.
-/
namespace FormLang.Stage2.LogicParserGuest
open SelfHost SelfHost.Stage1
open LogicSource (Bytes Tokens Lex)
open LogicCheck (Tactic)
open ProofDriver ProofJobs
open Tactics (reset Prepared)

/-- `r` is just before the final token terminator is written. `t` is just
before `begin` writes the first header word and initializes private tables. -/
structure Scripted (s r t : St) (goal script : Bytes) (a : Names) (gs : List Raw)
    (ts : Tokens) (ind : Option Nat) (steps : List Tactic) : Prop where
  lexed : Lexed s r goal script a gs (ts.map Raw.good)
  path : Run B.streams (reset r) B.begin_frame t
  prepared : Prepared (reset r) a t ts ind steps

variable {s r t u : St} {goal script : Bytes} {a : Names} {gs : List Raw} {ts xs : Tokens}
  {ind : Option Nat} {steps : List Tactic}

namespace Scripted
variable (h : Scripted s r t goal script a gs ts ind steps)
include h

theorem run : Run B.entry s B.begin_frame t := h.lexed.run.trans h.path

theorem script_lex : LogicSource.lex script = some ts := h.lexed.proof.iff.mpr rfl

theorem goal_lex : LogicSource.lex goal = some xs ↔ gs = xs.map Raw.good := h.lexed.claim.iff

theorem tactics : LogicSource.tactics ts = some (ind,steps) := h.prepared.parsed

/-- Physical token evidence remains available after every tactic write. -/
theorem goal_tape : Tactics.Tape t.mem a 2600000 (2600000 + gs.length) gs := by
  have tape := h.lexed.streams
  have len := tape.length
  refine ⟨?_,fun x mem => tape.valid x (List.mem_append_left _ mem),by decide,by omega,rfl⟩
  exact At_frame tape.goal fun i lo hi => h.prepared.mem.tokens lo (by
    simp only [List.length_append,List.length_map,List.length_singleton] at hi; omega)

/-- This is the actual header payload already written by `emit_step`. -/
theorem triples : At t.mem 1048578 (LogicSource.pack steps) := h.prepared.mem.triples

/-- The only remaining source syntax facts are those that the goal pass
must establish. In particular no caller supplies the source proof script,
its numeric arguments, the induction name, or any tactic triples. -/
theorem parse {claim : LogicLedger.Statement} (consumed : gs = xs.map Raw.good)
    (formula : LogicSource.Formula 129 .outer .loose xs claim [])
    (allowed : ∀ x, ind = some x → LogicLedger.admissible x claim = true) :
    LogicSource.parse goal script = some (claim,ind,LogicSource.pack steps) := by
  refine LogicSource.parse_iff.mpr ⟨steps,⟨h.lexed.size,
    ⟨xs,LogicSource.lex_iff.mp (h.goal_lex.mpr consumed),formula⟩,
    ⟨ts,LogicSource.lex_iff.mp h.script_lex,h.prepared.proof⟩,
    h.prepared.mem.bound,?_⟩,rfl⟩
  exact fun x eq => LogicSource.admissible_iff.mp (allowed x eq)

end Scripted

/-- Forward, stopping before any formula work, with no success premise. -/
theorem execute_script (data : At s.mem 524288 ((goal ++ 10 :: script) ++ [0]))
    (bound : goal.length + 1 + script.length ≤ 262144)
    (g : LogicSource.lex goal = some xs) (sc : LogicSource.lex script = some ts)
    (proof : LogicSource.tactics ts = some (ind,steps)) :
    ∃ r t a, Scripted s r t goal script a (xs.map Raw.good) ts ind steps := by
  obtain ⟨r,a,lexed⟩ := execute_lexer data bound g sc
  obtain ⟨t,path,post⟩ := lexed.streams.execute_tactics proof
  exact ⟨r,t,a,lexed,path,post⟩

/-- Backward, from the observed successful status. A bad number (127),
unused punctuation or a trailing token in the script is no longer possible. -/
theorem Success.lexer_tactics (ok : Success B.entry s u)
    (data : At s.mem 524288 ((goal ++ 10 :: script) ++ [0]))
    (bound : goal.length + 1 + script.length ≤ 262144) (nz : 0 ∉ goal ++ 10 :: script) :
    ∃ r t a gs ts ind steps, Scripted s r t goal script a gs ts ind steps ∧
      Success B.begin_frame t u := by
  obtain ⟨r,a,gs,raw,lexed,rest⟩ := ok.lexer data bound nz
  obtain ⟨t,ts,ind,steps,path,more,eq,_,prepared⟩ := lexed.streams.tactics rest
  rw [eq] at lexed
  exact ⟨r,t,a,gs,ts,ind,steps,⟨lexed,path,prepared⟩,more⟩

/-- Input and output are the driver's actual port observation. `valid`
accounts for the numeric bound and embedded-NUL exclusion, not lexical
success. `layout` fixes the intended split, not its acceptance. -/
theorem Fetched.lexer_tactics {bs : Artifact.Bytes} {h : RAM} {j : Job} {io : Ports}
    {s u : Isa.MSt} (call : Fetched bs h io j s u) (verified : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) (valid : j.valid (large (h 12012)) = true) (pre : precheck h io j = 0)
    (layout : j.text = goal ++ 10 :: script) :
    ∃ r t a gs ts ind steps, Scripted (NamedScalar.view 23 s) r t goal script a gs ts ind steps ∧
      Success B.begin_frame t (NamedScalar.view 23 u) := by
  obtain ⟨input,ok⟩ := call.success verified kind pre
  obtain ⟨bound,nz⟩ := packet_bounds kind valid
  rw [layout] at input bound nz
  rw [List.length_append,List.length_cons] at bound
  exact ok.lexer_tactics input (by omega) nz

/-- Specialization to the job generator's actual `use` expansion. The
split is by definition, including all premise text and `intro;` prefixes. -/
theorem Fetched.expanded {bs : Artifact.Bytes} {h : RAM} {io : Ports} {s u : Isa.MSt}
    {p : ProofSource.Logic} {name : Cells} {premises : List Cells}
    (call : Fetched bs h io ⟨4,[name],p.payload premises⟩ s u) (verified : LinuxSeed.verify bs = true)
    (valid : Job.valid (large (h 12012)) ⟨4,[name],p.payload premises⟩ = true)
    (pre : precheck h io ⟨4,[name],p.payload premises⟩ = 0) :
    ∃ r t a gs ts ind steps, Scripted (NamedScalar.view 23 s) r t (p.statement premises)
      (p.script premises) a gs ts ind steps ∧ Success B.begin_frame t (NamedScalar.view 23 u) :=
  call.lexer_tactics verified rfl valid pre rfl

end FormLang.Stage2.LogicParserGuest
