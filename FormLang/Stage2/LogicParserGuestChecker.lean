import FormLang.Stage2.LogicParserGuestReport

/-!
# Slot 12 to slot 13, without a deduction verdict

On every driver handoff, the very frame copied into the checker window
contains the numbered source proof and an arena closed under every edge
the checker can follow. This uses neither a separate witness search nor a
preflight or answer from the checker. It does not assert that any tactic
succeeds or relate the expanded text to an unexpanded module declaration.
-/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes pack pack_length)
open LogicCheck (Tactic)
open ProofDriver ProofJobs
open SelfHost SelfHost.Stage1

namespace Published
variable {w goal proof : Bytes} {claim : LogicLedger.Statement} {ind : Option Nat}
  {steps : List Tactic} (pub : Published w claim ind steps)
include pub

theorem header : ∃ root tail, w = steps.length :: root :: (pack steps ++ tail) := by
  obtain ⟨root,tail,eq⟩ := pub.1.payload
  have n : (pack steps).length / 3 = steps.length := by rw [pack_length]; omega
  rw [n] at eq
  exact ⟨root,tail,eq⟩

theorem script : LogicCheck.script w = some steps := by
  obtain ⟨root,tail,rfl⟩ := pub.header
  exact LogicSource.pack_script pub.1.2.2.2.2.1 root tail

theorem guest : LogicGuest.Framed w := by
  obtain ⟨_,_,_,_,rep,root,_⟩ := pub.2
  exact pub.1.guest rep root ⟨_,pub.script⟩

theorem decoded (parse : LogicSource.parse goal proof = some (claim,ind,pack steps)) :
    LogicSource.Parsed goal proof claim ind steps ∧ LogicSource.Numbered 0 steps := by
  obtain ⟨ts,grammar,indices,_,decode⟩ := LogicSource.parse_script parse
  obtain ⟨root,tail,eq⟩ := pub.1.payload
  have got := pub.script
  rw [eq,decode] at got
  cases got; exact ⟨grammar,indices⟩

/-- The relocated count, pointer, words, and denoted root all refer to
one frame, including any unused operands in its tactic triples. -/
theorem restored {h : RAM} :
    let m := restore h w
    m 524288 = steps.length ∧ At m 524290 (pack steps) ∧
      ∃ L, LogicCheck.Represents w L ∧ L (m 524289) = some (ProofLogic.goalOf claim ind) := by
  have input := (checker_fresh (h := h) (w := w)).input
  obtain ⟨L,_,_,_,rep,root,_⟩ := pub.2
  obtain ⟨_,_,eq⟩ := pub.header
  conv at input => rhs; rw [eq]
  rw [eq] at root
  obtain ⟨count,rest⟩ := At_cons.mp input
  obtain ⟨ptr,data⟩ := At_cons.mp rest
  exact ⟨count,(At_append.mp data).1,L,rep,by rw [ptr]; exact root⟩

end Published

/-- No layout, published length, AST, or postcondition on slot 13 in the
premises. `Report` is the slot-12 postcondition, also transportable from a
native observation of just the relevant words. -/
theorem Report.checker {j : Job} {h : RAM} {io : Ports} (out : Report j.text (parsed h io j))
    (kind : j.kind = 4) (pre : precheck h io j = 0) :
    let w := ProofDriver.frame h io j
    Fresh (restore h w) (h 12012) w ∧ LogicGuest.Framed w ∧
      ∃ g sc claim ind steps, j.text = g ++ 10 :: sc ∧ LogicSource.Parsed g sc claim ind steps ∧
        LogicSource.Numbered 0 steps ∧ LogicCheck.script w = some steps ∧ Published w claim ind steps := by
  have ok := (precheck_iff.mp pre).2.1
  obtain ⟨_,g,sc,x,i,ts,eq,parse,pub⟩ := out.resolve_left (fun bad => bad.1 ok)
  have start : src j = 1048576 := by rw [src,kind]; rfl
  have source : Published (ProofDriver.frame h io j) x i ts := by rw [ProofDriver.frame,start]; exact pub
  obtain ⟨grammar,indices⟩ := source.decoded parse
  exact ⟨checker_fresh,source.guest,g,sc,x,i,ts,eq,grammar,indices,source.script,source⟩

end FormLang.Stage2.LogicParserGuest
