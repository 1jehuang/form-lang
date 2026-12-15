import FormLang.Sys.KResidentProof
import FormLang.Sys.KServiceRecoveryHistory

/-!
# The prepayment barrier of a resident round

The bank at the start of the round determines every reservation. No response,
guest computation or prediction of success participates in that decision.
Owners are distinct, so the host can reserve in any order. At the barrier all
the post-round accounts are already settled, including those of owners whose
replies will be lost. Live grants are then consumed in ready-ring order.

This is an abstract, successful reservation path from settled, authenticated
lanes with exclusive access. It does not verify host I/O, storage, admission
quotas, or recovery after a partially reserved batch. A rejected resident
frame is represented by a local refusal, not a submission to a guest.
-/
namespace FormLang.Sys.KResident.Reservation
open KService KServiceRecovery
open KServiceSession (Frame)
open KReservation (settled)

/-- A preflight check on the wire and the supplied account only. -/
def job (a : Account) (f : Frame) : Option Job :=
  match h : f.decode with
  | none => none
  | some q =>
    letI : Decidable (Eligible a q) := by unfold Eligible; infer_instance
    if ok : Eligible a q then some ⟨a, f, q, h, ok⟩ else none

theorem job_some {a f j} (h : job a f = some j) : j.a = a ∧ j.f = f := by
  unfold job at h
  split at h <;> try contradiction
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

theorem job_none {a f} : job a f = none ↔ Refuse a f := by
  unfold job
  split
  next bad => exact ⟨fun _ => malformed bad, fun _ => rfl⟩
  next q ok =>
    split
    next good => exact ⟨fun h => by contradiction, fun no => False.elim (no q ok good)⟩
    next bad =>
      refine ⟨fun _ p hp => ?_, fun _ => rfl⟩
      cases Option.some.inj (ok.symm.trans hp)
      exact bad

/-- Every eligible request, including cancellation, yields exactly one job. -/
theorem job_self (j : Job) : job j.a j.f = some j := by
  cases j with
  | mk a f q decoded ready =>
    unfold job
    split
    next bad => rw [decoded] at bad; contradiction
    next p ok =>
      cases Option.some.inj (decoded.symm.trans ok)
      exact dite_eq_left ready

/-- No execution or publication of a reply in the reservation prefix. -/
def reserve (b : Bank) (f : Frame) : List Event :=
  match job (b f.owner) f with
  | none => []
  | some j => [(f.owner, .prepare j), (f.owner, .commit), (f.owner, .grant j)]

/-- The exact volatile state required at the barrier, not just its balance. -/
def staged (a : Account) (f : Frame) : Lane :=
  match job a f with
  | none => .idle (settled a)
  | some j => .granted j

private def close (a : Account) (f : Frame) (r : Response) (sent : Bool) : Action :=
  match job a f with
  | none => .reject f
  | some j => .finish j r sent

def finish (b : Bank) (sent : Entry → Bool) (e : Entry) : Event :=
  (e.frame.owner, close (b e.frame.owner) e.frame e.response (sent e))

theorem admitted_events {b : Bank} {e : Entry} {j : Job} (sent : Entry → Bool)
    (ready : job (b e.frame.owner) e.frame = some j) :
    reserve b e.frame = [(e.frame.owner, .prepare j), (e.frame.owner, .commit),
      (e.frame.owner, .grant j)] ∧ finish b sent e = (e.frame.owner, .finish j e.response (sent e)) :=
  ⟨by rw [reserve, ready], by rw [finish, close, ready]⟩

theorem refused_events {b : Bank} {e : Entry} (sent : Entry → Bool)
    (no : Refuse (b e.frame.owner) e.frame) :
    reserve b e.frame = [] ∧ finish b sent e = (e.frame.owner, .reject e.frame) :=
  ⟨by rw [reserve, job_none.mpr no], by rw [finish, close, job_none.mpr no]⟩

/-- A lost completion affects delivery only. `Action.reject` is local and
always visible in the recovery model. -/
def visible (sent : Entry → Bool) (e : Entry) : Option (Nat × Response) :=
  if e.response = .rejected ∨ sent e then some e.receipt else none

def events (b : Bank) (fs : List Frame) (es : List Entry) (sent : Entry → Bool) :=
  fs.flatMap (reserve b) ++ es.map (finish b sent)

private theorem overwrite (w : World) (i : Nat) (x y : Lane) :
    put (put w i x) i y = put w i y := by
  funext k
  by_cases eq : k = i <;> simp [put, eq]

private theorem prepay_one {b : Bank} {w : World} {f : Frame}
    (start : w f.owner = initial b f.owner) :
    Run w (reserve b f) (put w f.owner (staged (b f.owner) f)) := by
  unfold reserve staged
  cases eq : job (b f.owner) f with
  | none =>
    have same : put w f.owner (.idle (settled (b f.owner))) = w := by
      funext k
      by_cases h : k = f.owner
      · subst k; simp [put, start, initial]
      · simp [put, h]
    rw [same]
    exact .nil _
  | some j =>
    obtain ⟨ha, hf⟩ := job_some eq
    subst f
    refine .cons (by rw [start, ha]; rfl) (.prepare j)
      (.cons (by simp [put]) (.commit j) (.cons (by simp [put]) (.grant j) ?_))
    simp only [overwrite]
    exact .nil _

/-- The footprint of a reservation prefix. Its frame property is what lets
one permutation of the owners pay for another permutation's calls. -/
private theorem prepay {b : Bank} {fs : List Frame} (unique : (fs.map Frame.owner).Nodup)
    {w : World} (start : ∀ f ∈ fs, w f.owner = initial b f.owner) :
    ∃ u, Run w (fs.flatMap (reserve b)) u ∧
      (∀ f ∈ fs, u f.owner = staged (b f.owner) f) ∧
      ∀ i, i ∉ fs.map Frame.owner → u i = w i := by
  induction fs generalizing w with
  | nil => exact ⟨w, .nil _, by simp, fun _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    obtain ⟨here, later⟩ := List.forall_mem_cons.mp start
    have head := prepay_one here
    obtain ⟨u, tail, paid, other⟩ := ih rest (w := put w f.owner (staged (b f.owner) f)) (by
      intro g hg
      have ne : g.owner ≠ f.owner := fun e => fresh (List.mem_map.mpr ⟨g, hg, e⟩)
      simp [put, ne, later g hg])
    refine ⟨u, head.append tail, List.forall_mem_cons.mpr ⟨?_, paid⟩, ?_⟩
    · rw [other _ fresh]; simp [put]
    · intro i hi
      simp only [List.map_cons, List.mem_cons, not_or] at hi
      rw [other _ hi.2]; simp [put, hi.1]

private theorem other_owner {s f r t} (step : KServiceSession.Step s f r t)
    {i : Nat} (ne : i ≠ f.owner) : t i = s i := by
  cases step with
  | malformed => rfl
  | decoded ok _ => simp [KTrace.update, (Frame.bounds ok).1, ne]

/-- A real compiled call gives the receipt and the already prepaid account.
The rejected case instead has the identical account and no grant. -/
private theorem finish_one {s f r t} (step : KServiceSession.Step s f r t) (sent : Bool) :
    Move f.owner (staged (s f.owner) f) (close (s f.owner) f r sent) (initial t f.owner) ∧
    (staged (s f.owner) f).disk = settled (t f.owner) ∧
    reply (f.owner, close (s f.owner) f r sent) =
      if r = .rejected ∨ sent then some (f.owner, r) else none := by
  unfold staged close
  cases eq : job (s f.owner) f with
  | none =>
    have no := job_none.mp eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (step.refines.trans no.session.refines.symm)
    exact ⟨.reject no, rfl, by simp [reply]⟩
  | some j =>
    obtain ⟨ha, hf⟩ := job_some eq
    subst f
    obtain ⟨out, call⟩ := KTrace.Call.total j.a j.q
    have own := (Frame.bounds j.decoded).1
    have exec := KServiceSession.Step.decoded (s := s) j.decoded (out := out)
      (by rw [own, ← ha]; exact call)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (step.refines.trans exec.refines.symm)
    obtain ⟨balance, _, ticket⟩ := j.ledger call
    have accepted : out.1 ≠ .rejected := by
      intro bad
      rw [bad] at ticket
      contradiction
    have post : KTrace.update s j.q out.2 j.f.owner = j.after := by
      simp [KTrace.update, own, balance]
    rw [initial, post]
    refine ⟨.finish call sent, rfl, ?_⟩
    cases sent <;> simp [reply, accepted]

/-- While unwinding the resident history, only the owners still to come
need to agree with the original snapshot `b`. Every other lane is idle. -/
private theorem consume_paid {n s es m t} (hist : History n s es m t)
    (b : Bank) (sent : Entry → Bool) (unique : ((es.map Entry.frame).map Frame.owner).Nodup)
    {w : World} (before : ∀ f ∈ es.map Entry.frame, b f.owner = s f.owner)
    (live : ∀ f ∈ es.map Entry.frame, w f.owner = staged (b f.owner) f)
    (idle : ∀ i, i ∉ (es.map Entry.frame).map Frame.owner → w i = initial s i) :
    Run w (es.map (finish b sent)) (initial t) ∧
    (∀ i, (w i).disk = settled (t i)) ∧
    (∀ e ∈ es, (w e.frame.owner).disk = settled e.post) ∧
    (es.map (finish b sent)).filterMap reply = es.filterMap (visible sent) := by
  induction hist generalizing w with
  | nil n s =>
    have same : w = initial s := funext fun i => idle i (by simp)
    subst w
    exact ⟨.nil _, fun _ => rfl, by simp, rfl⟩
  | @cons n s f r u es m t step _ ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    obtain ⟨same, later⟩ := List.forall_mem_cons.mp before
    obtain ⟨here, stagedLater⟩ := List.forall_mem_cons.mp live
    have ne {g : Frame} (hg : g ∈ es.map Entry.frame) : g.owner ≠ f.owner :=
      fun eq => fresh (List.mem_map.mpr ⟨g, hg, eq⟩)
    have one := finish_one step (sent ⟨f, n+1, r, u f.owner⟩)
    rw [← same] at one
    obtain ⟨move, disk, reported⟩ := one
    obtain ⟨tail, settledTail, posts, replies⟩ := ih rest (w := put w f.owner (initial u f.owner))
      (fun g hg => (later g hg).trans (other_owner step (ne hg)).symm)
      (fun g hg => by rw [put, ite_eq_right (ne hg)]; exact stagedLater g hg) (by
        intro i hi
        by_cases eq : i = f.owner
        · simp [put, eq]
        · have free := idle i (fun h => (List.mem_cons.mp h).elim eq hi)
          simp [put, eq, free, initial, other_owner step eq])
    refine ⟨.cons here move tail, ?_, List.forall_mem_cons.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i
      rw [← settledTail]
      by_cases eq : i = f.owner
      · subst i; rw [here, disk]; simp [put, initial, Lane.disk]
      · simp [put, eq]
    · rw [here]; exact disk
    · intro e he
      have diff := ne (List.mem_map_of_mem (f := Entry.frame) he)
      simpa only [put, ite_eq_right diff] using posts e he
    · rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, replies]
      simp only [finish, visible, Entry.receipt, reported]

private theorem silent (b : Bank) (fs : List Frame) :
    (fs.flatMap (reserve b)).filterMap reply = [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih, List.append_nil]
    unfold reserve
    split <;> rfl

theorem nonrollback (b : Bank) (fs : List Frame) (es : List Entry) (sent : Entry → Bool) :
    ∀ i, Nonrollback i (events b fs es sent) := by
  intro i e h _
  rcases List.mem_append.mp h with front | back
  · obtain ⟨f, _, mem⟩ := List.mem_flatMap.mp front
    unfold reserve at mem
    split at mem
    · contradiction
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> trivial
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp back
    unfold finish close
    split <;> trivial

/-- `fs` is the host order and `es` is the guest order. At the cut, even
the idle owners have their *final* database and both anchor endpoints. -/
structure Paid (b : Bank) (fs : List Frame) (es : List Entry) (t : Bank)
    (sent : Entry → Bool) : Prop where
  order : fs.Perm (es.map Entry.frame)
  unique : (fs.map Frame.owner).Nodup
  barrier : ∃ w, Run (initial b) (fs.flatMap (reserve b)) w ∧
    (∀ f ∈ fs, w f.owner = staged (b f.owner) f) ∧
    (∀ i, (w i).disk = settled (t i)) ∧
    (∀ e ∈ es, (w e.frame.owner).disk = settled e.post) ∧
    Run w (es.map (finish b sent)) (initial t)
  replies : (events b fs es sent).filterMap reply = es.filterMap (visible sent)
  stable : ∀ i, Nonrollback i (events b fs es sent)

theorem Paid.run {b fs es t sent} (p : Paid b fs es t sent) :
    Run (initial b) (events b fs es sent) (initial t) := by
  obtain ⟨_, front, _, _, _, back⟩ := p.barrier
  exact front.append back

/-- The barrier does not require a particular scheduler, just one service
step per owner and the same frames in both permutations. -/
theorem realize {n b es m t fs} (hist : History n b es m t)
    (order : List.Perm fs (es.map Entry.frame)) (unique : (fs.map Frame.owner).Nodup)
    (sent : Entry → Bool) : Paid b fs es t sent := by
  obtain ⟨w, front, paid, idle⟩ := prepay unique (w := initial b) (b := b) (fun _ _ => rfl)
  have ids := order.map Frame.owner
  obtain ⟨back, balances, posts, receipts⟩ := consume_paid hist b sent (ids.nodup unique) (w := w)
    (fun _ _ => rfl) (fun f hf => paid f (order.mem_iff.mpr hf))
    (fun i hi => idle i (fun h => hi (ids.mem_iff.mp h)))
  exact ⟨order, unique, ⟨w, front, paid, balances, posts, back⟩,
    by rw [events, List.filterMap_append, silent, List.nil_append, receipts], nonrollback b fs es sent⟩

private theorem submitted {b : Bank} {fs : List Frame}
    (eligible : ∀ f ∈ fs, ¬ Refuse (b f.owner) f) :
    (fs.flatMap (reserve b)).filterMap submission = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨ready, later⟩ := List.forall_mem_cons.mp eligible
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (mt job_none.mp ready)
    rw [List.flatMap_cons, List.filterMap_append, ih later, reserve, hj]
    exact congrArg (· :: fs) (job_some hj).2

/-- When the host screened out refusals before constructing the ring, its
submission projection is exactly the chosen order, and every guest record
is a completion of that very reservation, including any lost reply. -/
theorem Paid.accepted {b fs es t sent} (p : Paid b fs es t sent)
    (eligible : ∀ f ∈ fs, ¬ Refuse (b f.owner) f) :
    (events b fs es sent).filterMap submission = fs ∧
    ∀ e ∈ es, ∃ j : Job, j.a = b e.frame.owner ∧ j.f = e.frame ∧ j.after = e.post ∧
      reserve b e.frame = [(e.frame.owner, .prepare j), (e.frame.owner, .commit),
        (e.frame.owner, .grant j)] ∧ finish b sent e = (e.frame.owner, .finish j e.response (sent e)) := by
  obtain ⟨w, _, live, _, posts, _⟩ := p.barrier
  have input {e : Entry} (he : e ∈ es) := p.order.mem_iff.mpr (List.mem_map_of_mem he)
  have jobAt {e : Entry} (he : e ∈ es) :=
    Option.ne_none_iff_exists'.mp (mt job_none.mp (eligible _ (input he)))
  constructor
  · rw [events, List.filterMap_append, submitted eligible]
    have noMore : (es.map (finish b sent)).filterMap submission = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro ev hev
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hev
      obtain ⟨_, eq⟩ := jobAt he
      rw [finish, close, eq]; rfl
    rw [noMore, List.append_nil]
  · intro e he
    obtain ⟨j, hj⟩ := jobAt he
    have account := posts e he
    rw [live _ (input he), staged, hj] at account
    exact ⟨j, (job_some hj).1, (job_some hj).2, congrArg KReservation.State.db account,
      admitted_events sent hj⟩

end FormLang.Sys.KResident.Reservation
