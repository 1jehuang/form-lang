import FormLang.Machine.RankBoot
import FormLang.Machine.RankCall
import FormLang.Machine.RankEnter
import FormLang.Machine.RankBody
import FormLang.Machine.RankPort

/-! Preservation for a complete source step, including user traps, arbitrary
    waits, ordinary faults and nested calls. No assumptions on the next state. -/
namespace FormLang.Machine.RankStep
open Proc GateOrigins Spine StackBound Supervisor Session LocalRank EndToEnd

variable {i f k} {sz : Sizes} {top : Nat} {s : State Out} {x y : Out}

private theorem ordinary (h : Kernel.Admitted i f k) (fit : Sized k sz) (sm : Ceiling top)
    {d : Site} (loc : At k sz top x (.site d)) (allow : Spine.Allowed f top x.frame d.stmt)
    (step : Observable.Step d x y) (p : Needs k x.frame (.site d)) (now : Call k x.frame d) :
    Here k y := by
  by_cases leave : ∃ v, d.stmt = .leave v
  · obtain ⟨v,l⟩ := leave
    have stack := loc.frame
    simp only [FrameAt,Needs,l] at stack p
    obtain ⟨_,prior,_,back⟩ := stack
    have ev := step.2.2
    simp only [Observable.eval,l,Stmt.eval,Option.some.injEq] at ev
    subst y
    exact LocalRank.resume h back p
  by_cases call : ∃ q vs, d.stmt = .call q vs
  · obtain ⟨_,_,c⟩ := call
    exact RankCall.step h fit sm loc allow step p now c
  by_cases entry : ∃ n l, d.stmt = .enter n l
  · obtain ⟨_,_,e⟩ := entry
    exact RankEnter.step h fit sm loc allow step p e
  apply RankBody.step h fit sm loc allow step p
  cases e : d.stmt <;> try trivial
  · exact (entry ⟨_,_,e⟩).elim
  · exact (call ⟨_,_,e⟩).elim
  · exact (leave ⟨_,e⟩).elim

private theorem interior (h : Kernel.Admitted i f k) (fit : Sized k sz) (sm : Ceiling s.top)
    (e : Input) (eq : s.out.next = .inside x) {r : Route} (loc : At k sz s.top x r)
    (allow : Session.Allowed f k s e) (old : Held k s) (now : Now k s) :
    Held k (advance k e s) := by
  intro y hy
  have hit := select h loc
  have p := old x eq r hit
  simp only [advance,eq,Supervisor.source,hit] at hy
  simp only [Session.Allowed,eq,Supervisor.Defined,hit] at allow
  cases r with
  | site d =>
    simp only [sourceAt] at hy
    cases ev : Observable.eval d x with
    | none => simp [ev] at hy
    | some z =>
      simp only [ev,Node.inside.injEq] at hy
      subst z
      exact ordinary h fit sm loc allow.1 ⟨loc.pc,loc.visible,ev⟩ p (now x eq d hit)
  | port o => exact RankPort.step h fit sm loc allow.1 p e.sample s.out.bank hy
  | startReturn => contradiction
  | trapReturn =>
    simp only [sourceAt,release] at hy
    split at hy <;> try contradiction
    split at hy <;> contradiction

theorem step (h : Kernel.Admitted i f k) (fit : Sized k sz) (e : Input) {m t}
    (link : Link f k sz m s t) (allow : Session.Allowed f k s e)
    (old : Held k s) (now : Now k s) : Held k (advance k e s) := by
  cases eq : s.out.next with
  | inside x =>
    have pair := link.pair.next
    rw [eq] at pair
    generalize t.out.next = u at pair
    cases pair with
    | inside rel =>
      obtain ⟨r,loc⟩ := rel.here
      exact interior h fit link.ceiling e eq loc allow old now
  | outside a m =>
    have q : Held k (quiet s) := old
    simp only [advance,eq]
    cases a <;> try exact q
    rename_i u
    dsimp only
    cases e.user u m s.out.bank with
    | none => exact q
    | some r => exact RankBoot.trap h r m s.out.bank

/-- Source-local preconditions give both the stack invariant and the
    next defined prefix. Neither a fuel limit nor a target trace is assumed. -/
theorem prefix_ok (ok : Kernel.admit i f = .ok k) {w : World} {n : Nat}
    (calls : ∀ j < n, Now k (spec f k w j))
    (separated : ∀ j < n, Access.Separated f k (spec f k w j) (w.input j)) :
    Held k (spec f k w n) ∧ EndToEnd.Defined f k w n := by
  have h := Kernel.admitted ok
  obtain ⟨sz,fit⟩ := SlotFit.valid h.slots
  induction n with
  | zero => exact ⟨RankBoot.start h w, fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨old,prior⟩ := ih (fun j l => calls j (by omega)) (fun j l => separated j (by omega))
    obtain ⟨t,_,link⟩ := linked h (sz := sz) fit prior
    have allow := Access.sufficient h (StackRank.sound h.stack) fit link (.inr (data old))
      (separated n (Nat.lt_succ_self _))
    refine ⟨step h fit _ link allow old (calls n (Nat.lt_succ_self _)),?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l | rfl
    · exact prior j l
    · exact allow

end FormLang.Machine.RankStep
