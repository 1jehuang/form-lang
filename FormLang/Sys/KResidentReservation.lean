import FormLang.Sys.KResidentReservationBatch

/-!
# Durable realizations of resident sessions

`Orders` picks an independent host reservation order for every ring. The
`Rounds` witness retains all payment barriers, the exact ring boundaries,
and the resident states used to start each subsequent round. The observable
reply stream can be thinned at completion events without changing the bank.
This thinning models delivery to callers, not missing acknowledgements in
an accepted resident transcript or permission to resume an uncertain VM.
-/
namespace FormLang.Sys.KResident
open KServiceSession (Frame)
open KServiceRecovery (Event Run initial reply submission Refuse Nonrollback)
open Reservation

/-- The same packet selection as `Batch.frames`, indexed by the host's
order instead of the guest's cursor. -/
def Batch.byOwner (b : Batch) (ids : List Nat) : List Frame :=
  ids.map fun i => ⟨i, (b.packets.lookup i).getD []⟩

theorem Batch.byOwner_ids (b : Batch) (ids : List Nat) :
    (b.byOwner ids).map Frame.owner = ids := by simp [byOwner, Function.comp_def]

private theorem Batch.byOwner_ring (b : Batch) (s : State) {ids : List Nat}
    (order : ids.Perm (owners b.mask)) :
    (b.byOwner ids).Perm ((play s b).entries.map Entry.frame) := by
  rw [play_frames]
  exact (order.trans (KReady.Progress.maskOrder_perm s.cursor b.mask).symm).map _

theorem Batch.Valid.byOwner_submitted {h s b} (ok : Batch.Valid h s b) {ids : List Nat}
    (order : ids.Perm (owners b.mask)) : (b.byOwner ids).Perm b.submitted :=
  (b.byOwner_ring s order).trans ok.permutation

/-- Reserve in any permutation of the mask's owners. All eligible owners
have their exact final balances before even the first ring completion. -/
theorem Batch.Valid.reservations {h s b} (ok : Batch.Valid h s b) {ids : List Nat}
    (order : ids.Perm (owners b.mask)) (sent : Entry → Bool) :
    Paid (bank s.accounts) (b.byOwner ids) (play s b).entries
      (bank (play s b).after.accounts) sent := by
  have unique : (b.submitted.map Frame.owner).Nodup := by
    rw [Batch.submitted, List.map_map]
    change (b.packets.map Prod.fst).Nodup
    rw [ok.ids]
    exact List.filter_sublist.nodup List.nodup_range
  exact Reservation.realize (play_history s b) (b.byOwner_ring s order)
    ((ok.byOwner_submitted order).symm.map Frame.owner |>.nodup unique) sent

namespace Reservation

/-- Exactly one permutation per batch. No requirement that a policy be
constant from one round to the next, even for identical masks. -/
inductive Orders : List Batch → List (List Nat) → Prop where
  | nil : Orders [] []
  | cons {b : Batch} {ids : List Nat} {bs os} (order : ids.Perm (owners b.mask))
      (rest : Orders bs os) : Orders (b::bs) (ids::os)

def ascending (bs : List Batch) := bs.map fun b => owners b.mask

theorem Orders.ascending (bs : List Batch) : Orders bs (Reservation.ascending bs) := by
  induction bs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih

/-- A phase-separated trace, not just an arbitrary recovery run with the
same endpoints. Each `Paid` certificate exposes a cut at the group barrier. -/
inductive Rounds (sent : Entry → Bool) :
    State → List Batch → List (List Nat) → List Entry → State → List Event → Prop where
  | stop (s) : Rounds sent s [] [] [] s []
  | turn {s : State} {b : Batch} {ids bs os es u log}
      (input : (b.byOwner ids).Perm b.submitted)
      (head : Paid (bank s.accounts) (b.byOwner ids) (play s b).entries
        (bank (play s b).after.accounts) sent)
      (tail : Rounds sent (play s b).after bs os es u log) :
      Rounds sent s (b::bs) (ids::os) ((play s b).entries ++ es) u
        (events (bank s.accounts) (b.byOwner ids) (play s b).entries sent ++ log)

theorem Rounds.refines {sent s bs os es u log} (rounds : Rounds sent s bs os es u log) :
    Run (initial (bank s.accounts)) log (initial (bank u.accounts)) ∧
    log.filterMap reply = es.filterMap (visible sent) ∧ ∀ i, Nonrollback i log := by
  induction rounds with
  | stop => exact ⟨.nil _, rfl, by simp [KServiceRecovery.Nonrollback]⟩
  | turn _ head _ ih =>
    obtain ⟨tail, receipts, stable⟩ := ih
    refine ⟨head.run.append tail, ?_, ?_⟩
    · rw [List.filterMap_append, head.replies, receipts, List.filterMap_append]
    · intro i e he
      exact (List.mem_append.mp he).elim (head.stable i e) (stable i e)

/-- The host only puts eligible packets into the resident ring. The check
is against each round's initial bank, before any guest invocation in it. -/
def Screened : State → List Batch → Prop
  | _, [] => True
  | s, b::bs => (∀ f ∈ b.submitted, ¬ Refuse (bank s.accounts f.owner) f) ∧
      Screened (play s b).after bs

/-- With host screening, there are no local refusals in the recovery trace.
Each caller-specified order is observable exactly in the prepare events. -/
theorem Rounds.accepted {sent s bs os es u log} (rounds : Rounds sent s bs os es u log)
    (screened : Screened s bs) :
    log.filterMap submission = (List.zipWith Batch.byOwner bs os).flatten ∧
    (log.filterMap submission).map Frame.owner = os.flatten ∧
    (log.filterMap submission).Perm (bs.flatMap Batch.submitted) := by
  induction rounds with
  | stop => exact ⟨rfl, rfl, .nil⟩
  | turn input head _ ih =>
    obtain ⟨eligible, rest⟩ := screened
    obtain ⟨frames, ids, perm⟩ := ih rest
    have prepared := head.accepted (fun f hf => eligible f (input.mem_iff.mp hf))
    rw [List.filterMap_append, prepared.1]
    exact ⟨by rw [frames]; rfl, by rw [List.map_append, Batch.byOwner_ids, ids]; rfl,
      input.append perm⟩

theorem visible_all : visible (fun _ => true) = some ∘ Entry.receipt := by
  funext e
  simp [visible]

end Reservation

private theorem Dialogue.reservations {h s bs out rounds es u orders}
    (d : Dialogue h s bs out rounds es u) (perm : Orders rounds orders) (sent : Entry → Bool) :
    ∃ log, Rounds sent s rounds orders es u log := by
  induction d generalizing orders with
  | stop => cases perm; exact ⟨[], .stop _⟩
  | turn ok _ ih =>
    cases perm with
    | cons order rest =>
      obtain ⟨log, tail⟩ := ih rest
      exact ⟨_, .turn (ok.byOwner_submitted order) (ok.reservations order sent) tail⟩

/-- The same initial accounts, per-turn post-accounts and final accounts
as the accepted transcript, for arbitrary reservation order and reply loss. -/
theorem Session.reservations {input output h rounds es u orders}
    (run : Session input output h rounds es u) (perm : Orders rounds orders) (sent : Entry → Bool) :
    ∃ log, Rounds sent h.start rounds orders es u log ∧
      Run (initial (bank h.accounts)) log (initial (bank u.accounts)) ∧
      log.filterMap reply = es.filterMap (visible sent) ∧ ∀ i, Nonrollback i log := by
  cases run with
  | run _ d =>
    obtain ⟨log, trace⟩ := d.reservations perm sent
    exact ⟨log, trace, trace.refines⟩

/-- In particular there exists a realization with ascending host order and
every receipt delivered in cursor order. This does not guarantee delivery. -/
theorem Session.reserved {input output h rounds es u} (run : Session input output h rounds es u) :
    ∃ log, Rounds (fun _ => true) h.start rounds (ascending rounds) es u log ∧
      Run (initial (bank h.accounts)) log (initial (bank u.accounts)) ∧
      log.filterMap reply = es.map Entry.receipt ∧ ∀ i, Nonrollback i log := by
  obtain ⟨log, trace, durable, receipts, stable⟩ :=
    run.reservations (Orders.ascending rounds) (fun _ => true)
  refine ⟨log, trace, durable, ?_, stable⟩
  rw [receipts, visible_all, List.filterMap_eq_map]

open KService
open KServiceRecovery (Job)

/-- Order 1,0 at the host, 0,1 at the guest. The invalid program loses its
reply but spends all three bytes. Cancellation at zero fuel still advances
the epoch. Both grants precede the first completion. -/
theorem Reservation.crossed :
    ∃ input output h b es u log, ∃ work cancel : Job,
      Session input output h [b] es u ∧
      Rounds (fun e => e.frame.owner == 1) h.start [b] [[1,0]] es u log ∧
      Run (initial (bank h.accounts)) log (initial (bank u.accounts)) ∧
      (∀ i, Nonrollback i log) ∧
      work.q = ⟨0,0,0,[255,1,2],false⟩ ∧ cancel.q = ⟨1,4,0,[],true⟩ ∧
      log = [(1,.prepare cancel), (1,.commit), (1,.grant cancel),
        (0,.prepare work), (0,.commit), (0,.grant work),
        (0,.finish work .invalid false), (1,.finish cancel .cancelled true)] ∧
      bank u.accounts 0 = ⟨1,0⟩ ∧ bank u.accounts 1 = ⟨5,0⟩ ∧
      log.filterMap reply = [(1,.cancelled)] := by
  let q : Request := ⟨0,0,0,[255,1,2],false⟩
  let c : Request := ⟨1,4,0,[],true⟩
  let work : Job := ⟨⟨0,3⟩, KServiceSession.frame q, q,
    Wire.decode_encode q ⟨by decide, by decide⟩, rfl, by decide, by decide⟩
  let cancel : Job := ⟨⟨4,0⟩, KServiceSession.frame c, c,
    Wire.decode_encode c ⟨by decide, by decide⟩, rfl, by decide, by decide⟩
  let h : Header := ⟨1,3,[(0,work.a), (1,cancel.a)]⟩
  let b : Batch := ⟨3,[(0,work.f.packet), (1,cancel.f.packet)]⟩
  have ids : owners 3 = [0,1] := by decide
  have valid : h.Valid := by
    refine ⟨by decide, by decide, by decide, by decide, ids.symm, ?_⟩
    simp [h, work, cancel, fits]
  have ok : b.Valid h h.start := by
    refine ⟨by decide, by decide, by decide, ids.symm, ?_, by decide⟩
    simp only [b, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(Frame.bounds work.decoded).2.2, (Frame.bounds cancel.decoded).2.2⟩
  have order : [1,0].Perm (owners b.mask) := by
    change [1,0].Perm (owners 3)
    rw [ids]; exact .swap 0 1 []
  have ring : b.order h.start = [0,1] := by decide
  have frames : b.frames h.start = [work.f, cancel.f] := by
    rw [Batch.frames, ring]
    simp [b, List.lookup_cons, work, cancel, KServiceSession.frame, q, c]
  have host : b.byOwner [1,0] = [cancel.f, work.f] := by
    simp [Batch.byOwner, b, List.lookup_cons, work, cancel, KServiceSession.frame, q, c]
  have records : (play h.start b).entries =
      [⟨work.f, 1, .invalid, work.after⟩, ⟨cancel.f, 2, .cancelled, cancel.after⟩] := by
    rw [play, frames]
    simp only [deliver, serve, work.decoded, cancel.decoded]
    rfl
  have session := Session.run valid (.turn ok (.stop _))
  have paid := ok.reservations order (fun e => e.frame.owner == 1)
  have trace := Rounds.turn (ok.byOwner_submitted order) paid (.stop _)
  obtain ⟨run, delivered, kept⟩ := trace.refines
  refine ⟨_, _, h, b, _, _, _, work, cancel, session, trace, run, kept,
    rfl, rfl, ?_, by decide, by decide, ?_⟩
  · let sent := fun e : Entry => e.frame.owner == 1
    have w := admitted_events (b := bank h.start.accounts)
      (e := ⟨work.f, 1, .invalid, work.after⟩) sent (job_self work)
    have c := admitted_events (b := bank h.start.accounts)
      (e := ⟨cancel.f, 2, .cancelled, cancel.after⟩) sent (job_self cancel)
    rw [records, host, events, List.flatMap_cons, List.flatMap_cons, List.map_cons, List.map_cons,
      c.1, w.1, w.2, c.2]
    rfl
  · rw [delivered, records]; rfl

end FormLang.Sys.KResident
