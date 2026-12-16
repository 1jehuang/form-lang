import FormLang.Architecture.ServiceResidentHelloTimeline
import FormLang.Architecture.ServiceResidentHelloLimits

/-! The controller greeting on the same status samples as the resident receipt.
The instruction projection ends at nonce intake or at the refusal OUT. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open Backend.X64 ServiceResidentWipe
open ServicePilotWirePoll (Status)

/-- A failed greeting accounts for the whole receipt, including its last
status sample. Not even a partial nonce has been consumed. -/
def Linked (x : XSt) (p : Prime.S) (st : Status) (j : Nat) (xs : List Traffic.Op)
    (tag : ServiceResident.Raw.Tag) : Prop :=
  ∃ i ok ys s, Evidence x p st i ok ys s ∧ i ≤ j ∧
    ((ok = true ∧ ys = Traffic.send bytes ∧ ∃ zs, xs = ys ++ zs) ∨
     (ok = false ∧ i = j ∧ ys = xs ∧ tag = .rejected ∧ Traffic.stream false xs = [])) ∧
    ∀ ie, Timeline x ie st (price st i ok ys.length) (terminal x p s ok)

theorem linked {ram cpu plan x p f st d limit j xs tag}
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (r : ServiceResident.Raw.Receipt ram x f st d limit j xs tag) : Linked x p st j xs tag := by
  obtain ⟨i,ok,ys,w,le,eq⟩ := receipt r
  obtain ⟨s,e⟩ := evidence boot set w
  refine ⟨i,ok,ys,s,e,le,?_,e.combined set⟩
  rcases eq with good | ⟨rfl,rfl,rfl,rfl⟩
  · exact .inl good
  · obtain ⟨_,_,_,pre,_,_⟩ := w.failed
    have silent := Traffic.send_stream false bytes
    change Traffic.send bytes = _ at pre
    rw [pre,Traffic.stream_append] at silent
    exact .inr ⟨rfl,rfl,rfl,rfl,(List.append_eq_nil_iff.mp silent).1⟩

/-- Both upper bounds are attained, without evaluating a million-step loop. -/
theorem achieved {ram cpu plan x p} (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (ie : Bool) :
    (∃ st s, Timeline x ie st 56001461 (.serial p s) ∧ s.reads = 7000000) ∧
    (∃ st s, Timeline x ie st 56021982 (terminal x p s false) ∧ s.reads = 7000000) := by
  constructor
  · obtain ⟨st,w,cost⟩ := sharp.1
    obtain ⟨s,e⟩ := evidence boot set w
    have t := e.combined set ie
    unfold price at t
    rw [cost] at t
    exact ⟨st,s,t,e.endAt.count⟩
  · obtain ⟨st,ys,w,cost⟩ := sharp.2
    obtain ⟨s,e⟩ := evidence boot set w
    have t := e.combined set ie
    unfold price at t
    rw [cost] at t
    exact ⟨st,s,t,e.endAt.count⟩

#print axioms linked
#print axioms achieved
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
