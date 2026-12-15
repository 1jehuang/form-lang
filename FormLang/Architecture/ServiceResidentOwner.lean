import FormLang.Architecture.ServiceResidentProgress

/-! Owner projections of counted service slices. This does not partition
scheduler or controller overhead, or make a timing claim. -/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs)
open Sys.KReady.Progress (Round)
open ServiceResidentCalls (work)

variable {ram : BootByteWalk.Bytes} {x y : XSt} {f : Inputs} {input output : Bytes}
  {h : Header} {bs : List Batch} {es : List Entry} {u : State} {rs : List Round} {k : Nat}

def charges (i : Nat) (es : List Entry) := (owned i es).map billed

private theorem local_work {as bs : List Entry}
    (frames : as.map Entry.frame = bs.map Entry.frame)
    (records : as.map (fun e => (e.response,e.post)) = bs.map (fun e => (e.response,e.post))) :
    as.map billed = bs.map billed ∧ as.filterMap work = bs.filterMap work := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at frames
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at frames records
      obtain ⟨prices,jobs⟩ := ih frames.2 records.2
      have eq : work a = work b := by rw [work,work,frames.1,records.1.1]
      rw [List.map_cons,List.map_cons,prices,List.filterMap_cons,List.filterMap_cons,jobs]
      simp only [billed,eq,and_self]

/-- Projected effects only, including histories cut within a turn. -/
theorem separate {n s es m t n2 s2 fs m2 t2 i}
    (a : History n s es m t) (b : History n2 s2 fs m2 t2)
    (initial : s i = s2 i)
    (visible : (owned i es).map Entry.frame = (owned i fs).map Entry.frame) :
    observation i es t = observation i fs t2 ∧ charges i es = charges i fs ∧
    (owned i es).filterMap work = (owned i fs).filterMap work := by
  have view := a.noninterference b initial visible
  refine ⟨view, local_work visible ?_⟩
  exact congrArg Prod.fst view

/-- Global publication numbers and interleavings need not agree. -/
theorem Execution.separate {ram' x' f' input' output' h' bs' es' u' rs' y' k' i}
    (a : Execution ram x f input output h bs es u rs y k)
    (b : Execution ram' x' f' input' output' h' bs' es' u' rs' y' k') (hi : i < 16)
    (initial : Admission.account Admission.bankLayout (Controller.start x h) i =
      Admission.account Admission.bankLayout (Controller.start x' h') i)
    (same : (bs.flatMap Batch.submitted).filter (fun p => i == p.owner) =
      (bs'.flatMap Batch.submitted).filter (fun p => i == p.owner)) :
    charges i es = charges i es' ∧
    (owned i es).filterMap work = (owned i es').filterMap work ∧
    (owned i es).map (fun e => (e.response,e.post)) =
      (owned i es').map (fun e => (e.response,e.post)) ∧
    Admission.account Admission.bankLayout y i = Admission.account Admission.bankLayout y' i := by
  rw [a.booted.held _ hi,b.booted.held _ hi] at initial
  have frames := (a.wire.submitted.2 i).trans (same.trans (b.wire.submitted.2 i).symm)
  obtain ⟨view,prices,jobs⟩ := ServiceResident.separate a.wire.history b.wire.history initial frames
  rw [observation,observation,Prod.mk.injEq] at view
  rw [a.run.live.held _ hi,b.run.live.held _ hi]
  exact ⟨prices,jobs,view⟩

/-- Prepending an entry contributes once exactly when its slot is present. -/
private theorem add_entry (e : Entry) (es : List Entry) {slots : List Nat}
    (unique : slots.Nodup) :
    (slots.map fun i => (charges i (e :: es)).sum).sum =
      (if e.frame.owner ∈ slots then billed e else 0) +
      (slots.map fun i => (charges i es).sum).sum := by
  induction slots with
  | nil => simp
  | cons i slots ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    rw [List.map_cons,List.sum_cons,ih rest,List.map_cons,List.sum_cons]
    by_cases eq : i = e.frame.owner
    · subst i
      simp [charges,owned,absent,Nat.add_assoc]
    · simp [charges,owned,eq,Ne.symm eq,Nat.add_left_comm]

theorem partition (valid : ∀ e ∈ es, e.frame.owner < 16) :
    ((es.filterMap work).map price).sum =
      ((List.range 16).map fun i => (charges i es).sum).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have mem := List.mem_range.mpr (valid e (by simp))
    rw [add_entry e es List.nodup_range,ite_eq_left mem,← ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))]
    cases job : work e <;> simp [billed,job]

/-- Attribute every prefix, not just the end-of-session total. For a
publication the final entry's owner is already charged, even when the
peer never acknowledges receipt. -/
theorem Publication.partition {v} {e : Entry} {ops nonce}
    (p : Publication ram f nonce x es ops k e v)
    (valid : ∀ a ∈ es, a.frame.owner < 16) :
    ∃ pre post, es = pre ++ e::post ∧
      let subtotal := ((List.range 16).map fun i => (charges i (pre ++ [e])).sum).sum
      subtotal ≤ k ∧ Controller.Measured x (pre ++ [e]) (Controller.publish v e.frame.owner) subtotal := by
  obtain ⟨pre,post,cut,bound,meter⟩ := p.meter
  have ok : ∀ a ∈ pre ++ [e], a.frame.owner < 16 := by
    intro a ha
    apply valid
    rw [cut,← List.singleton_append (x := e) (l := post),← List.append_assoc]
    exact List.mem_append_left _ ha
  rw [billed_total,ServiceResident.partition ok] at bound meter
  exact ⟨pre,post,cut,bound,meter⟩

/-- Exact partition of the same counted slices as `Execution.price_exact`. -/
theorem Execution.partition (run : Execution ram x f input output h bs es u rs y k) :
    k = ((List.range 16).map fun i => (charges i es).sum).sum :=
  run.price_exact.1.trans (ServiceResident.partition fun e he => (run.wire.channels e he).1)

theorem Online.separate {ram' x' f' input' output' h' bs' es' u' rs' y' k' i}
    (a : Online ram x f h input output bs rs es u y k)
    (b : Online ram' x' f' h' input' output' bs' rs' es' u' y' k') (hi : i < 16)
    (initial : Admission.account Admission.bankLayout (Controller.start x h) i =
      Admission.account Admission.bankLayout (Controller.start x' h') i)
    (same : (bs.flatMap Batch.submitted).filter (fun p => i == p.owner) =
      (bs'.flatMap Batch.submitted).filter (fun p => i == p.owner)) :
    charges i es = charges i es' ∧
    (owned i es).filterMap work = (owned i es').filterMap work ∧
    (owned i es).map (fun e => (e.response,e.post)) =
      (owned i es').map (fun e => (e.response,e.post)) ∧
    Admission.account Admission.bankLayout y i = Admission.account Admission.bankLayout y' i :=
  a.close.separate b.close hi initial same

theorem Online.partition (p : Online ram x f h input output bs rs es u y k) :
    k = ((List.range 16).map fun i => (charges i es).sum).sum :=
  p.close.partition

#print axioms separate
#print axioms partition
#print axioms Publication.partition
#print axioms Execution.separate
#print axioms Execution.partition
#print axioms Online.separate
#print axioms Online.partition
end FormLang.Architecture.ServiceResident
