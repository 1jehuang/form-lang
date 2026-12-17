import FormLang.Stage2.ProofBudgetOrdered

/-!
# First incomplete dispatch of a budgeted proof visit

The ordered dialogue with the total budget ports fixes the staged inputs,
including the one at which the audit first fails. Only earlier guests have
certified returns and clean arithmetic. No reply from the failing slot or
later in the dialogue is used to establish a verdict.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open HostedProof (St Event GuestCommand Guest Dispatch)
open ProofDriver (RAM)
open ProofDriver.Budget (ports reachedSlots clear Problem Incomplete problem_iff parser_mem checker_mem)

variable {seed : Bytes} {fuel : Nat} {h : RAM} {registers : Registers} {s : St} {es : List Event}

/-- An incomplete audit fails at a reached parser or an unskipped checker.
Select the first such rank, not just a job with a failing invocation. -/
theorem first_problem_slot (ok : LinuxSeed.verify seed = true) (bad : Incomplete seed fuel h) :
    ∃ k : Nat, ∃ cmd m, (reachedSlots seed fuel h)[k]? = some (cmd,m) ∧
      Problem seed fuel cmd m ∧
      ∀ i < k, ∃ c g, (reachedSlots seed fuel h)[i]? = some (c,g) ∧ clear seed fuel c g = true := by
  have failing : ∃ cmd m, (cmd,m) ∈ reachedSlots seed fuel h ∧ Problem seed fuel cmd m := by
    obtain ⟨j,seen,err⟩ := bad
    rcases err with err | ⟨pre,err⟩
    · exact ⟨_,_,parser_mem seen,err⟩
    exact ⟨_,_,checker_mem ⟨seen,pre⟩,err⟩
  generalize reachedSlots seed fuel h = slots at failing ⊢
  induction slots with
  | nil => obtain ⟨_,_,hit,_⟩ := failing; cases hit
  | cons slot slots ih =>
    cases test : clear seed fuel slot.1 slot.2 with
    | false => exact ⟨0,_,_,rfl,(problem_iff ok).mpr test,fun i lt => (Nat.not_lt_zero i lt).elim⟩
    | true =>
      obtain ⟨cmd,m,hit,err⟩ := failing
      have ne : (cmd,m) ≠ slot := by
        rintro rfl
        exact Bool.false_ne_true (((problem_iff ok).mp err).symm.trans test)
      obtain ⟨k,c,g,found,gap,before⟩ := ih ⟨cmd,m,(List.mem_cons.mp hit).resolve_left ne,err⟩
      refine ⟨k+1,c,g,found,gap,?_⟩
      intro i lt
      cases i with
      | zero => exact ⟨_,_,rfl,test⟩
      | succ i => exact before i (Nat.lt_of_succ_lt_succ lt)

/-- Localize the first missing return or failed arithmetic check in the
actual visit. The gap certifies only the request input, not a response.
At every earlier guest the same rank supplies both dispatch and audit. -/
theorem Visit.first_gap (v : Visit h (ports seed fuel) registers s es)
    (ok : LinuxSeed.verify seed = true) (bad : Incomplete seed fuel h) :
    ∃ pre e tail m, es = pre ++ e :: tail ∧ GuestCommand e ∧ Guest e.before m ∧
      (reachedSlots seed fuel h)[(guestEvents pre).length]? = some (e.command,m) ∧
      Problem seed fuel e.command m ∧
      (∀ a ∈ pre, GuestCommand a → ∃ j g,
        Dispatch a.command g (ports seed fuel j a.command g) a ∧ clear seed fuel a.command g = true) ∧
      (∀ i < (guestEvents pre).length, ∃ cmd g,
        (reachedSlots seed fuel h)[i]? = some (cmd,g) ∧ clear seed fuel cmd g = true) := by
  obtain ⟨len,order⟩ := v.guest_order
  obtain ⟨k,cmd,m,slot,gap,before⟩ := first_problem_slot ok bad
  have lt : k < (guestEvents es).length := by
    rw [len]
    exact (List.getElem?_eq_some_iff.mp slot).choose
  obtain ⟨e,hit⟩ : ∃ e, (guestEvents es)[k]? = some e := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨pre,tail,pos,rfl,guest⟩ := guestEvents_get_iff.mp hit
  obtain ⟨_,g,atGap,call⟩ := order hit
  obtain ⟨sameCmd,sameInput⟩ := Prod.mk.inj (Option.some.inj (slot.symm.trans atGap))
  subst cmd g
  refine ⟨pre,e,tail,m,pos,guest,call.input,slot,gap,?_,before⟩
  intro a mem request
  have kept : a ∈ guestEvents pre := List.mem_filter.mpr ⟨mem,decide_eq_true request⟩
  obtain ⟨i,atPre⟩ := List.mem_iff_getElem?.mp kept
  have earlier := (List.getElem?_eq_some_iff.mp atPre).choose
  have app : guestEvents es = guestEvents pre ++ guestEvents (e :: tail) := by
    rw [pos]
    exact List.filter_append pre (e :: tail)
  have atVisit : (guestEvents es)[i]? = some a := by
    rw [app,List.getElem?_append_left earlier,atPre]
  obtain ⟨j,g,atCall,dispatch⟩ := order atVisit
  obtain ⟨c,x,atSlot,checked⟩ := before i earlier
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (atSlot.symm.trans atCall))
  exact ⟨j,_,dispatch,checked⟩

end FormLang.Stage2.ProofGate.Port
