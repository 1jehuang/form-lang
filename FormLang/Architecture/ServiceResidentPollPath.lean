import FormLang.Architecture.ServiceResidentPollCursor

/-! Disjoint results of one complete port schedule. A refused schedule
contains a terminal certificate for the interrupted stage. A permanent
low-mask wait has a clean *online* cursor, not a fictitious shutdown. -/
namespace FormLang.Architecture.ServiceResident.ResidentPoll
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {whole rest : List Batch} {front : List Op}

inductive Fault (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (whole : List Batch) (status : Status) (j : Nat) : List Op → Prop where
  | opening {xs : List Op} : HeaderMeter status h j false xs → Abort.Early.Failed x h xs →
      Fault ram x f h whole status j xs
  | batch {bs rest : List Batch} {b : Batch} {es : List Entry} {s : State} {y : XSt}
      {k i : Nat} {front xs : List Op} :
      whole = bs ++ b :: rest → Cursor ram x f h status bs es s y k i front →
      Traffic.schedule h whole = front ++ Traffic.rounds h s (b::rest) →
      Meter status i (Traffic.turn h s b) 5165 j false xs →
      Abort.Loss ram x f h es s y k b status i j xs →
      Fault ram x f h whole status j (front ++ xs)
  | closing {es : List Entry} {s : State} {y : XSt} {k i : Nat} {front xs : List Op} :
      Cursor ram x f h status whole es s y k i front →
      Traffic.schedule h whole = front ++ Abort.drain s →
      Meter status i (Abort.drain s) 13 j false xs →
      (xs.length < 2 ∨ Abort.Marked true (xs.length-2)) →
      Abort.StopSite → Abort.IntakeSites (Traffic.read resident) → xs.length < 14 →
      Abort.Shutdown x y y (y.set 1 0) → Fault ram x f h whole status j (front ++ xs)

theorem Fault.closed (bad : Fault ram x f h whole status j xs) :
    Refusal status 0 (Traffic.schedule h whole) j xs ∧ ∃ w, Abort.Rejected x w := by
  cases bad with
  | opening m early => exact ⟨refusal (m.run.cut _),_,early.result⟩
  | batch _ c eq m loss =>
    rw [eq,Traffic.rounds]
    exact ⟨refusal (c.moved.append (m.run.cut _)),loss.rejected⟩
  | closing c eq m _ _ _ _ ret =>
    rw [eq]; exact ⟨refusal (c.moved.append m.run),_,ret.rejected⟩

structure Waiting (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (whole : List Batch) (status : Status) : Prop where
  boundary : ∃ bs rest es s y k i front, whole = bs ++ rest ∧
    Cursor ram x f h status bs es s y k i front ∧
    Traffic.schedule h whole = front ++ Traffic.rounds h s rest ∧
    ∀ n, Traffic.Quiet status false i n

theorem Waiting.never (a : Waiting ram x f h whole status) :
    ∀ j pass xs, ¬ Walk status 0 (Traffic.schedule h whole) j pass xs := by
  obtain ⟨_,rest,_,_,_,_,_,_,_,c,eq,q⟩ := a.boundary
  rw [eq]
  cases rest <;> simp only [Traffic.rounds,Traffic.turn,Traffic.intake,List.cons_append] <;>
    exact Abort.blocked c.moved q

theorem Complete.walk (a : Complete ram x f h whole status j) :
    Walk status 0 (Traffic.schedule h whole) j true (Traffic.schedule h whole) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,eq,m,_⟩ := a.endState
  rw [eq]; exact c.moved.append m.run

def Outcome (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (whole : List Batch) (status : Status) : Prop :=
  Waiting ram x f h whole status ∨ (∃ j xs, Fault ram x f h whole status j xs) ∨
    ∃ j, Complete ram x f h whole status j

/-- Continue at this very NEXT. No replacement CPU or reset of the status
index between batches. Only a full transfer of NEXT advances the cursor. -/
theorem Cursor.resume (c : Cursor ram x f h status bs es s y k i front)
    (valid : Offers h s.count rest) (splitAt : whole = bs ++ rest)
    (eq : Traffic.schedule h whole = front ++ Traffic.rounds h s rest) :
    Outcome ram x f h whole status := by
  induction rest generalizing bs es s y k i front with
  | nil =>
    rw [List.append_nil] at splitAt
    subst whole
    rcases drain s status i with quiet | ⟨j,pass,xs,m⟩
    · exact .inl ⟨bs,[],es,s,y,k,i,front,(List.append_nil bs).symm,c,eq,quiet.1⟩
    cases pass with
    | false =>
      obtain ⟨_,_,_,p,_⟩ := c.online
      obtain ⟨ret,whereAt,stop,mask,lt⟩ := Abort.refused_stop p m.run
      exact .inr (.inl ⟨_,_,.closing c eq m whereAt stop mask lt ret⟩)
    | true =>
      have full := m.full rfl
      subst xs
      exact .inr (.inr ⟨j,c.finish eq m⟩)
  | cons b rest ih =>
    obtain ⟨ok,tail⟩ := Offers.cons.mp valid
    rcases turn ok status i with quiet | ⟨j,pass,xs,m⟩
    · exact .inl ⟨bs,b::rest,es,s,y,k,i,front,splitAt,c,eq,quiet.1⟩
    cases pass with
    | false =>
      obtain ⟨_,_,_,p,_⟩ := c.online
      exact .inr (.inl ⟨_,_,.batch splitAt c eq m (Abort.failed_turn p ok m.run)⟩)
    | true =>
      have full := m.full rfl
      subst xs
      obtain ⟨_,_,_,_,_,next⟩ := c.next ok m
      apply ih next tail
      · rw [List.append_assoc,List.singleton_append]; exact splitAt
      · rw [List.append_assoc]; exact eq

theorem classify (armed : Startup.Armed ram x) (valid : h.Valid) (ok : Offers h 0 bs)
    (f : Controller.Inputs) (status : Status) : Outcome ram x f h bs status := by
  obtain ⟨i,pass,xs,m⟩ := header valid status
  cases pass with
  | false => exact .inr (.inl ⟨_,_,.opening m (Abort.Early.failed armed valid m.run)⟩)
  | true =>
    have full := m.full rfl
    subst xs
    exact (begin_at armed valid f m).resume (rest := bs) ok rfl rfl

#print axioms Fault.closed
#print axioms Waiting.never
#print axioms Complete.walk
#print axioms Cursor.resume
#print axioms classify
end FormLang.Architecture.ServiceResident.ResidentPoll
