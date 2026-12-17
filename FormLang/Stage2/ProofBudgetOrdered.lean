import FormLang.Stage2.ProofBudgetPhysical
import FormLang.Stage2.ProofBudgetExact

/-!
# Guest instruction counts in proof-thread order

Filter only the reset and report traffic out of the ordered dialogue. A
guest's index is the number of guest events in its actual thread prefix,
so even identical requests at different positions are counted separately.
The slot alignment uses only the ordered `Visit`. The guest instruction
counts of a returning `Direct` execution additionally require verified
seed bytes and the audit of the same input and fuel, with the LinuxExec
assumptions of the physical path. These are not host overhead or elapsed
time. No successful proof verdict is required.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open LinuxExec (State)
open HostPort (Window)
open HostedProof (St Event Ordered GuestCommand Dispatch Reset Reports Printed)
open ProofDriver (RAM Ports Trace parser parserInput precheck restore attempt_iff)
open ProofDriver.Budget (audit ports invoke reachedSlots reachedCounts clear_iff slot_clear)
open ProofJobs (Job Cells)

variable {seed : Bytes} {w : Window} {fuel i a : Nat} {x y : State} {h : RAM}
  {s : St} {es rest : List Event} {tr : Trace} {e : Event} {io : Ports} {js : List Job}

/-- All parser and checker requests, in order, including rejecting calls. -/
def guestEvents (es : List Event) : List Event :=
  es.filter fun e => decide (10 ≤ e.command ∧ e.command ≤ 15)

private theorem keep (guest : GuestCommand e) : guestEvents (e :: es) = e :: guestEvents es := by
  unfold GuestCommand at guest
  simp only [guestEvents,List.filter_cons,decide_eq_true_eq,ite_eq_left guest]

private theorem skip (other : ¬ GuestCommand e) : guestEvents (e :: es) = guestEvents es := by
  unfold GuestCommand at other
  simp only [guestEvents,List.filter_cons,decide_eq_true_eq,ite_eq_right other]

private theorem request {j : Job} {large : Bool} {r : Event} (valid : j.valid large = true)
    (reset : Reset r) (cmd : e.command = parser j.kind ∨ e.command = parser j.kind + 1) :
    guestEvents (r :: e :: es) = e :: guestEvents es := by
  have other : ¬ GuestCommand r := by rw [GuestCommand,reset.command]; decide
  rw [skip other]
  apply keep
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have lo := valid.1.1.1
  have hi := valid.1.1.2.1
  unfold parser at cmd
  unfold GuestCommand
  omega

private theorem noPrints {k : Nat} {ns : List Cells} (logs : Printed k a ns es) :
    guestEvents es = [] := by
  induction logs with
  | nil => rfl
  | cons p q r _ ih =>
    simpa [guestEvents,List.filter_cons,p.command,q.command,r.command] using ih

private theorem reports {j : Job} (logs : Reports h j a es) :
    guestEvents (es ++ rest) = guestEvents rest := by
  unfold Reports at logs
  split at logs
  · rw [logs,List.nil_append]
  have empty := noPrints logs
  unfold guestEvents at empty ⊢
  rw [List.filter_append,empty,List.nil_append]

/- Use both lengths and indexed lookups: membership alone would lose
   repeated events, and a zip alone could hide a truncated tail. -/
private structure Aligned {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) : Prop where
  length : xs.length = ys.length
  get : ∀ {i : Nat} {x}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y

private theorem Aligned.nil {α β : Type} {R : α → β → Prop} : Aligned R [] [] :=
  ⟨rfl,by simp⟩

private theorem Aligned.cons {α β : Type} {R : α → β → Prop} {x : α} {y : β}
    {xs : List α} {ys : List β} (head : R x y) (tail : Aligned R xs ys) :
    Aligned R (x :: xs) (y :: ys) := by
  refine ⟨congrArg Nat.succ tail.length,?_⟩
  intro i v hit
  cases i with
  | zero => cases Option.some.inj hit; exact ⟨y,rfl,head⟩
  | succ i => exact tail.get (i := i) hit

private def Matched (io : Ports) (e : Event) (slot : Nat × RAM) : Prop :=
  ∃ j, Dispatch slot.1 slot.2 (io j slot.1 slot.2) e

private theorem ordered (ord : Ordered h io a js es) :
    Aligned (Matched io) (guestEvents es) (js.flatMap fun j =>
      (parser j.kind,parserInput h j) ::
        if precheck h io j = 0 then [(parser j.kind + 1,restore h (ProofDriver.frame h io j))] else []) := by
  induction ord with
  | nil => exact .nil
  | @reject _ j _ _ ok failed r p =>
    rw [request ok r (.inl p.command),List.flatMap_cons,ite_eq_right failed]
    exact .cons ⟨j,p⟩ .nil
  | @decline _ j _ _ _ _ ok passed _ r p u c =>
    rw [request ok r (.inl p.command),request ok u (.inr c.command),List.flatMap_cons,ite_eq_left passed]
    exact .cons ⟨j,p⟩ (.cons ⟨j,c⟩ .nil)
  | @cons _ j _ _ _ _ _ _ _ ok passed r p u c logs _ ih =>
    rw [request ok r (.inl p.command),request ok u (.inr c.command),reports logs,
      List.flatMap_cons,ite_eq_left (attempt_iff.mp passed).1]
    exact .cons ⟨j,p⟩ (.cons ⟨j,c⟩ ih)

/-- Every reached slot has a corresponding guest event, with the same
rank and staged input. A dispatch here is the ordered dialogue with the
budget ports, not evidence that the bounded invocation returned. -/
theorem Visit.guest_order {registers : Registers} (v : Visit h (ports seed fuel) registers s es) :
    (guestEvents es).length = (reachedSlots seed fuel h).length ∧
    ∀ {i : Nat} {e}, (guestEvents es)[i]? = some e → ∃ j m,
      (reachedSlots seed fuel h)[i]? = some (e.command,m) ∧
      Dispatch e.command m (ports seed fuel j e.command m) e := by
  have calls : Aligned (Matched (ports seed fuel)) (guestEvents es) (reachedSlots seed fuel h) :=
    ordered v.done.ordered
  refine ⟨calls.length,?_⟩
  intro i e hit
  obtain ⟨⟨cmd,m⟩,slot,j,obs⟩ := calls.get hit
  change Dispatch cmd m (ports seed fuel j cmd m) e at obs
  have command := obs.command
  subst cmd
  exact ⟨j,m,slot,obs⟩

/-- A successful audit prevents `filterMap` from dropping any count. -/
private theorem measured (tests : audit seed fuel h = true) :
    Aligned (fun slot n => ∃ b, invoke seed fuel slot.1 slot.2 = some b ∧ b.count = n)
      (reachedSlots seed fuel h) (reachedCounts seed fuel h) := by
  have all : ∀ slot ∈ reachedSlots seed fuel h, ∃ b, invoke seed fuel slot.1 slot.2 = some b := by
    rintro ⟨cmd,m⟩ hit
    obtain ⟨b,eval,_⟩ := clear_iff.mp (slot_clear tests hit)
    exact ⟨b,eval⟩
  unfold reachedCounts
  generalize reachedSlots seed fuel h = slots at all ⊢
  induction slots with
  | nil => exact .nil
  | cons slot slots ih =>
    obtain ⟨b,eval⟩ := all _ (.head _)
    simp only [List.filterMap_cons,eval,Option.map_some]
    exact .cons ⟨b,eval,rfl⟩ (ih fun _ hit => all _ (.tail _ hit))

/-- The filtered index is the rank of this particular occurrence in the
unfiltered list, not the index of some equal event. -/
theorem guestEvents_get_iff : (guestEvents es)[i]? = some e ↔
    ∃ pre rest, es = pre ++ e :: rest ∧ (guestEvents pre).length = i ∧ GuestCommand e := by
  constructor
  · intro hit
    induction es generalizing i with
    | nil => simp [guestEvents] at hit
    | cons v es ih =>
      by_cases guest : GuestCommand v
      · rw [keep guest] at hit
        cases i with
        | zero => cases Option.some.inj hit; exact ⟨[],es,rfl,rfl,guest⟩
        | succ i =>
          obtain ⟨pre,rest,rfl,rfl,cmd⟩ := ih (i := i) hit
          exact ⟨v :: pre,rest,rfl,by rw [keep guest,List.length_cons],cmd⟩
      rw [skip guest] at hit
      obtain ⟨pre,rest,rfl,rfl,cmd⟩ := ih hit
      exact ⟨v :: pre,rest,rfl,by rw [skip guest],cmd⟩
  rintro ⟨pre,rest,rfl,rfl,guest⟩
  have app : guestEvents (pre ++ e :: rest) = guestEvents pre ++ guestEvents (e :: rest) :=
    List.filter_append pre (e :: rest)
  rw [app,keep guest,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

/-- No missing or extra calls. The slot and count at each guest rank
belong to the invocation between the two adjacent thread segments of
that occurrence. The canonical input and overlaid reply agree as well. -/
structure CountOrder (seed : Bytes) (w : Window) (fuel : Nat) (x : State) (h : RAM)
    (es : List Event) (y : State) : Prop where
  slots : (guestEvents es).length = (reachedSlots seed fuel h).length
  counts : (guestEvents es).length = (reachedCounts seed fuel h).length
  occurrence : ∀ {pre e rest}, es = pre ++ e :: rest → GuestCommand e →
    ∃ r m b, PhysicalAt seed w fuel x y pre e rest r ∧
      (reachedSlots seed fuel h)[(guestEvents pre).length]? = some (e.command,m) ∧
      invoke seed fuel e.command m = some b ∧
      Dispatch e.command m (LinuxExec.view b.window b.final).mem e ∧ r.count = b.count ∧
      (reachedCounts seed fuel h)[(guestEvents pre).length]? = some r.count

theorem Direct.count_order (direct : Direct seed w fuel x h s es tr y)
    (ok : LinuxSeed.verify seed = true) (tests : audit seed fuel h = true) :
    CountOrder seed w fuel x h es y := by
  obtain ⟨len,calls⟩ := direct.observed.toVisit.guest_order
  have counts := measured tests
  refine ⟨len,len.trans counts.length,?_⟩
  intro pre e rest pos guest
  have hit := guestEvents_get_iff.mpr ⟨pre,rest,pos,rfl,guest⟩
  obtain ⟨j,m,slot,obs⟩ := calls hit
  obtain ⟨_,count,b,eval,rfl⟩ := counts.get slot
  obtain ⟨r,here,_⟩ := direct.physical_at pos guest
  have call : Physical seed w fuel x y es e r := ⟨guest,pre,rest,pos,here⟩
  have eq := call.count_eq ok obs.input eval
  rw [ports,eval] at obs
  exact ⟨r,m,b,here,slot,eval,obs,eq,by rw [eq]; exact count⟩

/-- Recover the physical position and both measurements directly by index. -/
theorem CountOrder.get (order : CountOrder seed w fuel x h es y)
    (hit : (guestEvents es)[i]? = some e) :
    ∃ pre rest, es = pre ++ e :: rest ∧ (guestEvents pre).length = i ∧ GuestCommand e ∧
    ∃ r m b, PhysicalAt seed w fuel x y pre e rest r ∧
      (reachedSlots seed fuel h)[i]? = some (e.command,m) ∧ invoke seed fuel e.command m = some b ∧
      Dispatch e.command m (LinuxExec.view b.window b.final).mem e ∧ r.count = b.count ∧
      (reachedCounts seed fuel h)[i]? = some r.count := by
  obtain ⟨pre,rest,pos,rfl,guest⟩ := guestEvents_get_iff.mp hit
  exact ⟨pre,rest,pos,rfl,guest,order.occurrence pos guest⟩

end FormLang.Stage2.ProofGate.Port
