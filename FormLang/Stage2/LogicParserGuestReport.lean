import FormLang.Stage2.LogicParserGuestPacket
import FormLang.Stage2.ProofLogicFootprint

/-!
# Slot 12: observable replies

The guest can still fail on a syntactically valid packet, for example when
an allocation check fails. Rejection must publish zero words. On success
the statement, induction name and every tactic operand come from the exact
split of the input packet, not from an assumed label map or a checker bit.
The caller reads the length *reported by the guest*, not an external size.
-/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes pack)
open ProofDriver ProofJobs
open SelfHost (At)

abbrev Published (w : Cells) (claim : LogicLedger.Statement) (ind : Option Nat)
    (steps : List LogicCheck.Tactic) :=
  ProofLogic.Framed w (pack steps) ∧ ∃ L a b n, LogicCheck.Represents w L ∧
    w[1]?.bind L = some (ProofLogic.goalOf claim ind) ∧ ProofLogic.Footprint w L a b n

def Report (text : Cells) (m : RAM) : Prop :=
  (m 524286 ≠ 0 ∧ m 524287 = 0) ∨
    m 524286 = 0 ∧ ∃ goal script claim ind steps, text = goal ++ 10 :: script ∧
      LogicSource.parse goal script = some (claim,ind,pack steps) ∧
      Published (read m 1048576 (m 524287)) claim ind steps

namespace Report
variable {text goal script : Bytes} {m m' h : RAM} {io : Ports} {j : Job}

/-- Recover a designated split once the consumer has established strict
lexing. This remains true even if the proposed input slices are arbitrary. -/
theorem publication (out : Report text m) (ok : m 524286 = 0)
    (layout : text = goal ++ 10 :: script) :
    ∃ claim ind steps, LogicSource.parse goal script = some (claim,ind,pack steps) ∧
      Published (read m 1048576 (m 524287)) claim ind steps := by
  obtain ⟨_,g,sc,x,i,steps,eq,parse,pub⟩ := out.resolve_left (fun bad => bad.1 ok)
  obtain ⟨left,right,_⟩ := LogicSource.parse_transport parse
  have gl : Slice g := fun d mem => by have := left d mem; omega
  have sl : Slice sc := fun d mem => by have := right d mem; omega
  obtain ⟨rfl,rfl⟩ := gl.split_unique sl (eq.symm.trans layout)
  exact ⟨x,i,steps,parse,pub⟩

theorem invalid (out : Report text m) (layout : text = goal ++ 10 :: script)
    (none : LogicSource.parse goal script = Option.none) : m 524286 ≠ 0 ∧ m 524287 = 0 := by
  have fail : m 524286 ≠ 0 := by
    intro ok
    obtain ⟨_,_,_,parse,_⟩ := out.publication ok layout
    rw [none] at parse; contradiction
  exact out.resolve_right (fun good => fail good.1)

theorem length (out : Report text m) : m 524287 ≤ 1024578 := by
  rcases out with ⟨_,empty⟩ | ⟨_,_,_,_,_,_,_,_,framed,_⟩
  · omega
  simpa only [read_length] using framed.2.2.1

theorem success_iff (out : Report text m) : m 524286 = 0 ↔ m 524287 ≠ 0 := by
  rcases out with ⟨bad,empty⟩ | ⟨ok,_,_,_,_,_,_,_,framed,_⟩
  · exact iff_of_false bad (fun nz => nz empty)
  have lo := framed.2.1
  rw [read_length] at lo
  exact iff_of_true ok (by omega)

/-- No agreement about scratch cells, unreturned frame tails or addresses
beyond the guest window is needed. -/
theorem transport (out : Report text m) (status : m' 524286 = m 524286)
    (len : m' 524287 = m 524287)
    (cells : ∀ i, 1048576 ≤ i → i < 1048576 + m 524287 → m' i = m i) : Report text m' := by
  have same : At m' 1048576 (read m 1048576 (m 524287)) :=
    SelfHost.Stage1.At_frame read_at fun i lo hi => cells i lo (by rwa [read_length] at hi)
  have eq := read_eq same
  rw [read_length] at eq
  unfold Report at out ⊢
  rw [status,len,eq]; exact out

/-- One fixed bound, independent of any reported length. -/
theorem window (out : Report text m) (same : ∀ i, i < 2073154 → m' i = m i) : Report text m' := by
  have := out.length
  exact out.transport (same _ (by decide)) (same _ (by decide)) (fun i _ hi => same i (by omega))

/-- On the verified guest's two possible replies, `proofs.form` never
rejects a malformed frame with code 3. The parser may still reject with 2.
Nothing here asserts any logical validity of the tactics. -/
theorem guard (out : Report j.text (parsed h io j)) (kind : j.kind = 4) :
    precheck h io j = if parsed h io j 524286 = 0 then 0 else 2 := by
  by_cases ok : parsed h io j 524286 = 0
  · rw [ite_eq_left ok]
    obtain ⟨_,_,_,_,_,_,_,_,framed,_⟩ := out.resolve_left (fun bad => bad.1 ok)
    have start : src j = 1048576 := by rw [src,kind]; rfl
    apply precheck_iff.mpr
    refine ⟨out.success_iff.mp ok,ok,?_⟩
    rw [frame,start]
    exact logic_source kind framed
  · simp only [precheck,ok,ne_eq,not_false_eq_true,or_true,ite_true,ite_false]

/-- The exact published words at the address used by this driver's job. -/
theorem frame (out : Report j.text (parsed h io j)) (kind : j.kind = 4)
    (pre : precheck h io j = 0) (layout : j.text = goal ++ 10 :: script) :
    ∃ claim ind steps, LogicSource.parse goal script = some (claim,ind,pack steps) ∧
      Published (ProofDriver.frame h io j) claim ind steps := by
  have start : src j = 1048576 := by rw [src,kind]; rfl
  rw [ProofDriver.frame,start]
  exact out.publication (precheck_iff.mp pre).2.1 layout

end Report
end FormLang.Stage2.LogicParserGuest
