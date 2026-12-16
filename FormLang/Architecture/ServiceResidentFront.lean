import FormLang.Architecture.ServiceResidentFrontObserver
import FormLang.Architecture.ServiceResidentNonce

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentWipe ServiceResident.Raw
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)

/-! These are results about the original runner. No guard, postulated
memory correspondence, or successful full session is needed at a cut. -/
variable {ram cpu plan} {x : XSt} {ie : Bool} {st d : Status} {n : Nat} {v : State}

/-- Data cuts reached while the loop is active include the live post-setup
ring and slot. The byte at index 'written' is still old even with a full AL. -/
theorem intake_cut {p s} (boot : Startup.Run ram cpu plan x)
    (run : launch x ie st d n = some (.intake p s)) :
    Scheduler.Table s.base (Sys.Kernel.rec 15) 0 ∧ s.base.m.mem 0x11b018 = 0x1003da ∧
    s.rx ≤ 8 ∧ (∀ i, i < 8 → Prime.image s.base.m.mem (0x11b408+i) =
      if i < committed s then d i else Prime.image p.mem (0x11b408+i)) := by
  have r := reached boot run
  have tape := r.source_eq
  cases r with
  | intake set a =>
    obtain ⟨table,slot,_⟩ := a.ring boot set
    refine ⟨table,slot,a.bound,?_⟩
    intro i _
    simpa only [State.source,State.written,State.seed,Nat.le_add_right,true_and,
      Nat.add_lt_add_iff_left,Nat.add_sub_cancel_left] using tape (0x11b408+i)

/-- Derive a bound on the entire startup slice, even for a receipt that
later waits forever, rejects a batch, or is cut before STOP. -/
theorem Linked.limit {p j xs tag} (h : Linked x p st d j xs tag) (ie : Bool) :
    ∃ n v, Timeline x ie st d n v ∧ 1632 ≤ n ∧ n ≤ 120022037 := by
  rcases h with ⟨u,e,_,_,t⟩ | ⟨i,k,y,ok,ops,u,s,r⟩
  · obtain ⟨_,lo,hi,_⟩ := e.failure rfl
    exact ⟨_,_,t ie,by omega,by omega⟩
  · refine ⟨_,_,r.all ie,?_⟩
    by_cases pass : ok = true ∧ y ≠ 0
    · obtain ⟨_,lo,hi⟩ := r.onward pass.1 pass.2
      exact ⟨lo,by omega⟩
    · have no : ok = false ∨ y = 0 := by cases ok <;> simp_all
      obtain ⟨_,_,_,lo,hi,_⟩ := r.reject no
      exact ⟨by omega,hi⟩

/-- The same state that resumes to the endpoint has the memory, device and
pending-input guarantees. This quantifies over every cut, including zero. -/
theorem Timeline.isolated (t : Timeline x ie st d n v) (boot : Startup.Run ram cpu plan x)
    (k : Nat) (le : k ≤ n) :
    ∃ u, launch x ie st d k = some u ∧ Frame ram x ie st d u ∧
      runAt x ie st d (n-k) u = some v ∧ (k < n → ¬Done u) ∧
      ∀ alt data, (∀ q, q < reads u → alt q = st q) → (∀ q, q < cursor u → data q = d q) →
        launch x ie alt data k = some u := by
  obtain ⟨u,cut,rest,first,_,_,same⟩ := t.cuts k le
  exact ⟨u,cut,frame boot cut,rest,first,same⟩

#print axioms intake_cut
#print axioms Linked.limit
#print axioms Timeline.isolated
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
