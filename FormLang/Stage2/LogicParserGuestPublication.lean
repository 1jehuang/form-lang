import FormLang.Stage2.LogicParserGuestFormula
import FormLang.Stage2.LogicParserGuestChecker
import FormLang.Stage2.LogicInstanceGuest

/-!
# Complete slot-12 execution and publication

There are no syntax, successful parse, adequate arena space or final frame
assumptions in `execute`. Both a rejected packet and a published frame
come with a path from the true entry to the unique halt. `Fetched.report`
then identifies the endpoint of *any* observed run of the verified module.
Only the success projections take a precheck hypothesis. In particular
that precheck is not used to show that the guest writes a bounded frame.
-/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes pack)
open SelfHost (At)
open ProofDriver ProofJobs

variable {s p u : St} {text goal script : Bytes} {claim : LogicLedger.Statement}
  {ind : Option Nat} {steps : List LogicCheck.Tactic}

/-- The dictionary comes from the original token streams. The rows,
physical root and script all come from the very same `parsed` state. -/
theorem Assembled.finish (front : Assembled s p goal script claim ind steps) :
    Failed B.parsed p ∨ ∃ u, Success B.parsed p u ∧
      Published (read u.mem 1048576 (u.mem 524287)) claim ind steps := by
  obtain ⟨_,_,_,_,_,_,commands,_,_,out⟩ := front.phases
  exact Instances.publication_or_reject out.ready.inv commands.lexed.streams.dict
    out.binders out.root out.count out.first out.triples commands.lo commands.hi commands.small

theorem execute (input : At s.mem 524288 (text ++ [0])) (cap : text.length ≤ 262144)
    (nz : 0 ∉ text) : ∃ u, Run B.entry s B.halt u ∧ Report text u.mem := by
  rcases assemble_or_reject input cap nz with ⟨u,path,bad⟩ | ⟨g,sc,p,x,i,steps,eq,built⟩
  · exact ⟨u,path,.inl bad⟩
  rcases built.finish with ⟨u,path,bad⟩ | ⟨u,ok,pub⟩
  · exact ⟨u,built.run.trans path,.inl bad⟩
  exact ⟨u,built.run.trans ok.run,.inr ⟨ok.status,g,sc,x,i,steps,eq,built.parse,pub⟩⟩

theorem Run.report (path : Run B.entry s B.halt u) (input : At s.mem 524288 (text ++ [0]))
    (cap : text.length ≤ 262144) (nz : 0 ∉ text) : Report text u.mem := by
  obtain ⟨t,actual,out⟩ := execute input cap nz
  rw [Instances.terminal_unique path actual]
  exact out

namespace Fetched
variable {bs : Artifact.Bytes} {h : RAM} {io : Ports} {j : Job} {s u : Isa.MSt}

theorem report (call : Fetched bs h io j s u) (verified : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) (valid : j.valid (large (h 12012)) = true) : Report j.text (parsed h io j) := by
  obtain ⟨input,path⟩ := call.run verified kind
  obtain ⟨cap,nz⟩ := packet_bounds kind valid
  rw [← call.output]
  exact path.report input cap nz

theorem precheck_eq (call : Fetched bs h io j s u) (verified : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) (valid : j.valid (large (h 12012)) = true) :
    precheck h io j = if parsed h io j 524286 = 0 then 0 else 2 :=
  (call.report verified kind valid).guard kind

/-- Malformed input, including deferred lexical errors, causes actual
parser failure (code 2), not malformed frame (3) or checker failure (4). -/
theorem invalid (call : Fetched bs h io j s u) (verified : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) (valid : j.valid (large (h 12012)) = true)
    (layout : j.text = goal ++ 10 :: script) (bad : LogicSource.parse goal script = none) :
    parsed h io j 524286 ≠ 0 ∧ parsed h io j 524287 = 0 ∧ frame h io j = [] ∧ precheck h io j = 2 := by
  have out := call.report verified kind valid
  obtain ⟨status,len⟩ := out.invalid layout bad
  exact ⟨status,len,List.length_eq_zero_iff.mp (frame_length.trans len),
    (out.guard kind).trans (ite_eq_right status)⟩

/-- Statement, induction choice, exact script words and the logical root
of the relocated frame. No success from the deduction checker is needed. -/
theorem publication (call : Fetched bs h io j s u) (verified : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) (valid : j.valid (large (h 12012)) = true) (pre : precheck h io j = 0)
    (layout : j.text = goal ++ 10 :: script) :
    let w := frame h io j
    ∃ claim ind steps, LogicSource.parse goal script = some (claim,ind,pack steps) ∧
      ProofLogic.Framed w (pack steps) ∧ ∃ L a b n, LogicCheck.Represents w L ∧
        w[1]?.bind L = some (ProofLogic.goalOf claim ind) ∧ ProofLogic.Footprint w L a b n :=
  (call.report verified kind valid).frame kind pre layout

theorem publication_expanded {q : ProofSource.Logic} {name : Cells} {premises : List Cells}
    (call : Fetched bs h io ⟨4,[name],q.payload premises⟩ s u) (verified : LinuxSeed.verify bs = true)
    (valid : Job.valid (large (h 12012)) ⟨4,[name],q.payload premises⟩ = true)
    (pre : precheck h io ⟨4,[name],q.payload premises⟩ = 0) :
    let w := frame h io ⟨4,[name],q.payload premises⟩
    ∃ claim ind steps, LogicSource.parse (q.statement premises) (q.script premises) =
      some (claim,ind,pack steps) ∧ ProofLogic.Framed w (pack steps) ∧
      ∃ L a b n, LogicCheck.Represents w L ∧ w[1]?.bind L = some (ProofLogic.goalOf claim ind) ∧
        ProofLogic.Footprint w L a b n :=
  call.publication verified rfl valid pre rfl

/-- Direct slot-13 entry contract even when no text split has been supplied. -/
theorem checker (call : Fetched bs h io j s u) (verified : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) (valid : j.valid (large (h 12012)) = true) (pre : precheck h io j = 0) :
    let w := frame h io j
    Fresh (restore h w) (h 12012) w ∧ LogicGuest.Framed w ∧
      ∃ g sc x i ts, j.text = g ++ 10 :: sc ∧ LogicSource.Parsed g sc x i ts ∧
        LogicSource.Numbered 0 ts ∧ LogicCheck.script w = some ts ∧ Published w x i ts :=
  (call.report verified kind valid).checker kind pre

end Fetched
end FormLang.Stage2.LogicParserGuest
