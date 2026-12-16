import FormLang.Architecture.ServiceResidentHelloStop
import FormLang.Architecture.ServiceResidentHelloFirst
import FormLang.Architecture.ServiceResidentHelloSegments
import FormLang.Architecture.ServiceResidentHelloChanges
import FormLang.Architecture.ServiceResidentHelloCleanup

/-! One uninterrupted run. In the serial-failure case it reaches the debug
OUT with the actual caller, stack, and ring page, not a reset fixture. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open Backend.X64 ServiceResidentWipe
open ServicePilotWirePoll (Status)

structure Timeline (x : XSt) (ie : Bool) (st : Status) (n : Nat) (t : State) : Prop where
  actual : launch x ie st n = some t
  done : Done t
  exact : ∀ k, (∃ v, launch x ie st k = some v ∧ Done v) ↔ k = n
  past : ∀ k, n < k → launch x ie st k = none
  cuts : ∀ k, k ≤ n → ∃ v, launch x ie st k = some v ∧ runAt x ie st (n-k) v = some t ∧
    (k < n → ¬Done v) ∧ count v ≤ count t ∧
    ∀ alt, (∀ i, i < count v → alt i = st i) → launch x ie alt k = some v

variable {x : XSt} {p : Prime.S} {st : Status} {i : Nat} {pass : Bool}
  {ys : List Traffic.Op} {u : S}

private theorem timeline {ie n t} (path : launch x ie st n = some t) (out : Done t) :
    Timeline x ie st n t := by
  obtain ⟨fuel,past,cuts⟩ := first path out
  refine ⟨path,out,fuel,past,?_⟩
  intro k le
  obtain ⟨v,a,b,c⟩ := cuts k le
  exact ⟨v,a,b,c,ordered b, future a⟩

theorem Evidence.entered (e : Evidence x p st i pass ys u) (set : Prime.Setup x p) (ie : Bool) :
    launch x ie st (1419 + bill st i pass ys.length) = some (hand x ie p u) := by
  have a := setup_run (x := x) (st := st) (ie := ie) set.actual
  have b := serial_run (x := x) (p := p) (ie := ie) e.steps
  have eq : enter p = hand x ie p (start p) := by
    rw [enter,ite_eq_left set.boundary.1,hand,ite_eq_right]
    change p.pc ≠ 0x1003da
    rw [set.boundary.1]; decide
  rw [eq] at a
  exact link a b

theorem Evidence.combined (e : Evidence x p st i pass ys u) (set : Prime.Setup x p) (ie : Bool) :
    Timeline x ie st (price st i pass ys.length) (terminal x p u pass) := by
  have path := e.entered set ie
  cases pass
  · have pc := (e.endAt.rejected rfl).1
    have mapped := (e.failure rfl).2.2.2.2
    rw [pc] at mapped
    obtain ⟨last,out,_⟩ := cleaned (ie := ie) (st := st) pc mapped
    refine timeline (link path last) ?_
    change (Scrub.final resident (returned x p u).r false).out ≠ none
    rw [out]; exact nofun
  · have pc := (e.endAt.accepted rfl).1
    rw [hand, ite_eq_right (show u.pc ≠ 0x1003da by rw [pc]; decide)] at path
    exact timeline path pc

#print axioms Evidence.entered
#print axioms Evidence.combined
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
