import FormLang.Architecture.ServicePilotTickRound

/-! A finite chain of paid invocations. Each plan fixes a permitted pattern
at every possible guest length, so there is no successful-run precondition.
Index by admitted call, not by interrupt or polling count. -/
namespace FormLang.Architecture.ServicePilotTickHistory
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open ServicePilotHistory (Schedule expected bytes Result)
open ServicePilotRecurring (counter Cleared)
open ServicePilotReentry (Local)
open ServicePilotTickRound (Plan Step step)
open ServicePilotTickReady (Ready)
open Guest.Low.Wrapper (response)

abbrev Plans := Nat → Plan

/-- The reply is read from the returned machine, which is also the *only*
input to the next placement. Guest and dispatch counts are separate. -/
inductive Chain (ram : Bytes) (f : Schedule) (plans : Plans) :
    Nat → XSt → List Request → List Response → XSt → Nat → Nat → Prop where
  | nil (i x) : Chain ram f plans i x [] [] x 0 0
  | cons {i x q y n d qs rs z m e} (head : Step ram (f i) (plans i) x q y n d)
      (tail : Chain ram f plans (i+1) y qs rs z m e) :
      Chain ram f plans i x (q::qs) (response y::rs) z (n+m) (d+e)

variable {ram : Bytes} {f : Schedule} {plans : Plans} {i n d : Nat} {x y z : XSt}
  {qs as bs : List Request} {rs : List Response}

theorem total (r : Ready ram x) (f : Schedule) (plans : Plans) (i : Nat)
    (small : ∀ q ∈ qs, q.code.length ≤ 256) :
    ∃ y n d, Chain ram f plans i x qs (qs.map expected) y n d := by
  induction qs generalizing i x with
  | nil => exact ⟨_,_,_,.nil _ _⟩
  | cons q qs ih =>
    obtain ⟨size, rest⟩ := List.forall_mem_cons.mp small
    obtain ⟨t,h,e,a⟩ := step r (f i) (plans i) q size
    obtain ⟨r',ret,_,_⟩ := a.post
    obtain ⟨y,n,d,c⟩ := ih r' (i+1) rest
    rw [List.map_cons, ← ret.answer]
    exact ⟨_,_,_,.cons a c⟩

/-- The original response, counter and guest budget contract continues to
hold, without asserting that charged states equal uninterrupted states. -/
theorem Chain.result (h : Chain ram f plans i x qs rs y n d)
    (r : Ready ram x) (fit : counter x < W64) :
    Result x qs rs y n ∧ Ready ram y ∧ (qs ≠ [] → Local y) ∧ d ≤ 2*qs.length := by
  induction h with
  | nil =>
    exact ⟨⟨r.live,fun ne => False.elim (ne rfl),(Nat.mod_eq_of_lt fit).symm,rfl,by simp [bytes]⟩,
      r,fun ne => False.elim (ne rfl),Nat.le_refl _⟩
  | @cons i x q y n d qs rs z m e a tail ih =>
    obtain ⟨r',ret,cache,cap⟩ := a.post
    obtain ⟨t,ready,last,limit⟩ := ih r' (by rw [ret.count]; exact Nat.mod_lt _ (by decide))
    have clean : Cleared z ∧ Local z := by
      by_cases ne : qs = []
      · subst qs; cases tail; exact ⟨ret.clean,cache⟩
      · exact ⟨t.clean ne,last ne⟩
    refine ⟨⟨t.live,fun _ => clean.1,?_,?_,?_⟩,ready,fun _ => clean.2,?_⟩
    · rw [t.count,ret.count,Nat.mod_add_mod,List.length_cons]
      exact congrArg (· % W64) (by omega)
    · rw [ret.answer,t.answers,List.map_cons]
    · have := ret.cost
      have cost := t.cost
      simp only [bytes,List.map_cons,List.sum_cons,List.length_cons] at cost ⊢
      omega
    · rw [List.length_cons]; omega

/-- No new schedule seed, raw heap or device boundary is inserted at a cut. -/
theorem Chain.split (h : Chain ram f plans i x (as ++ bs) rs y n d) :
    ∃ mid us vs k l a b, Chain ram f plans i x as us mid k a ∧
      Chain ram f plans (i+as.length) mid bs vs y l b ∧ rs = us ++ vs ∧ n = k+l ∧ d = a+b := by
  induction as generalizing i x rs n d with
  | nil => exact ⟨_,[],_,_,_,_,_,.nil _ _,h,rfl,(Nat.zero_add _).symm,(Nat.zero_add _).symm⟩
  | cons q as ih =>
    cases h with
    | cons head rest =>
      obtain ⟨mid,us,vs,k,l,a,b,left,right,rfl,rfl,rfl⟩ := ih rest
      rw [List.length_cons, show i+(as.length+1) = i+1+as.length by omega]
      exact ⟨_,_,_,_,_,_,_,.cons head left,right,rfl,(Nat.add_assoc ..).symm,(Nat.add_assoc ..).symm⟩

theorem Chain.append {us vs k l a b} (h : Chain ram f plans i x as us y k a)
    (tail : Chain ram f plans (i+as.length) y bs vs z l b) :
    Chain ram f plans i x (as ++ bs) (us ++ vs) z (k+l) (a+b) := by
  induction h with
  | nil => simpa using tail
  | @cons i x q y n d qs rs t m e head _ ih =>
    rw [List.length_cons, show i+(qs.length+1) = i+1+qs.length by omega] at tail
    rw [Nat.add_assoc,Nat.add_assoc d]
    exact .cons head (ih tail)

#print axioms total
#print axioms Chain.result
#print axioms Chain.split
#print axioms Chain.append
end FormLang.Architecture.ServicePilotTickHistory
