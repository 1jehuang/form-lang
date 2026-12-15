import FormLang.Sys.KReservation
import FormLang.Sys.KServiceSession

/-!
# One crashable service lane

Trusted ingress authenticates `Frame.owner`, serializes that owner and stages
only the granted request in the private arena of `KTrace.Call`. Prepare, DB
commit and publication are separate boundaries. Only a live grant can call
or cancel. Restart discards all volatile authority, even after DB commit.

As in `KReservation`, accounts stand for authentic, collision-free digests.
A restart can substitute *any* database. `Action.Nonrollback` is the separate
assumption about the protected anchor, not a property of SQLite or a theorem
about hardware. No delivery, timing, fairness or physical erasure guarantee.
-/
namespace FormLang.Sys.KServiceRecovery
open KService KReservation
open KServiceSession (Frame)

/-- Revoking an unused ticket is free. No inspection of program opcodes. -/
def price (q : Request) : Nat := if q.cancel then 0 else q.code.length

def Eligible (a : Account) (q : Request) : Prop :=
  q.epoch = a.epoch ∧ a.epoch < 2^64-1 ∧ price q ≤ a.fuel

def Refuse (a : Account) (f : Frame) : Prop :=
  ∀ q, f.decode = some q → ¬ Eligible a q

theorem malformed {a f} (bad : Frame.decode f = none) : Refuse a f := by
  intro q ok; rw [bad] at ok; contradiction

theorem refused {a f q} (ok : Frame.decode f = some q) : Refuse a f ↔
    q.epoch ≠ a.epoch ∨ 2^64-1 ≤ a.epoch ∨ a.fuel < price q := by
  have iff : Refuse a f ↔ ¬ Eligible a q := by
    refine ⟨fun h => h q ok, fun h p hp => ?_⟩
    cases Option.some.inj (ok.symm.trans hp); exact h
  rw [iff, Eligible]; omega

/-- In particular, refusals cannot run guest code. A wire rejection does
not cause even a zero-price reservation. -/
theorem Refuse.session {b : Bank} {f : Frame} (no : Refuse (b f.owner) f) :
    KServiceSession.Step b f .rejected b := by
  cases ok : f.decode with
  | none => exact .malformed ok
  | some q =>
    have own := (Frame.bounds ok).1
    have bad := no q ok
    rw [← own] at bad
    have denied : KTrace.admit (b q.owner) q = false := by
      apply decide_eq_false
      rintro ⟨e,room,c,_,fuel⟩
      exact bad ⟨e,room,by simpa [price,c] using fuel⟩
    have eq : dispatch KInvoke.engine (b q.owner) q = (.rejected,b q.owner) := by
      unfold dispatch
      split
      · rfl
      next ticket =>
        have e : q.epoch = (b q.owner).epoch := by omega
        have room : (b q.owner).epoch < 2^64-1 := by omega
        split
        next c => exact False.elim (bad ⟨e,room,by simp [price,c]⟩)
        next c =>
          split
          · rfl
          next budget => exact False.elim (bad ⟨e,room,by simp [price,c]; omega⟩)
    have step := KServiceSession.Step.decoded (s := b) ok (.denied denied)
    rw [eq] at step
    rw [step.rejected_unchanged] at step
    exact step

/-- Volatile data retained by the lock holder. Only the wire decoder and
pre-execution checks are involved, not a predicted result or guest run. -/
structure Job where
  a : Account
  f : Frame
  q : Request
  decoded : f.decode = some q
  ready : Eligible a q

def Job.after (j : Job) := debit j.a (price j.q)

theorem Job.debited (j : Job) :
    j.after.fuel + price j.q = j.a.fuel ∧ j.after.epoch = j.q.epoch + 1 ∧
    j.after.epoch < 2^64 := by
  obtain ⟨e,room,fuel⟩ := j.ready
  exact ⟨Nat.sub_add_cancel fuel,by rw [e]; rfl,by change j.a.epoch + 1 < _; omega⟩

theorem Job.admission (j : Job) : KTrace.admit j.a j.q = !j.q.cancel := by
  obtain ⟨e,room,fuel⟩ := j.ready
  have size := (Frame.bounds j.decoded).2.1.2
  cases c : j.q.cancel <;> simp [KTrace.admit,price,c,e,room,size] at fuel ⊢
  exact fuel

theorem Job.cancelled (j : Job) {out} (call : KTrace.Call j.a j.q out)
    (cancel : j.q.cancel = true) : out = (.cancelled,⟨j.a.epoch+1,j.a.fuel⟩) := by
  rw [call.refines]
  simp [dispatch,j.ready.1,Nat.not_le_of_lt j.ready.2.1,cancel]

/-- Every non-cancel completion, including an invalid program with a lost
reply, has an actual compiled guest and reset run behind the receipt. -/
theorem Job.executed (j : Job) {out} (call : KTrace.Call j.a j.q out)
    (work : j.q.cancel = false) :
    ∃ p s t u c d, KInvoke.Loaded j.q p s ∧ KInvoke.Completed p s t u c d ∧
      out.1 = KInvoke.receipt t := by
  cases call with
  | denied no => simp [j.admission,work] at no
  | execute _ load machine => exact ⟨_,_,_,_,_,_,load,machine,rfl⟩

/-- Recover the ledger from the real call, including invalid code, without
assuming in the transition relation that the result matches the reservation. -/
theorem Job.ledger (j : Job) {out} (call : KTrace.Call j.a j.q out) :
    out.2 = j.after ∧ KServiceLedger.charge j.q out.1 = price j.q ∧
    KServiceLedger.tickets out.1 = 1 := by
  obtain ⟨e,room,fuel⟩ := j.ready
  have size := (Frame.bounds j.decoded).2.1.2
  rw [call.refines]
  cases c : j.q.cancel with
  | true => simp [dispatch,e,Nat.not_le_of_lt room,c,after,price,debit,
      KServiceLedger.charge,KServiceLedger.tickets]
  | false =>
    simp only [price,c,Bool.false_eq_true,↓reduceIte] at fuel
    simp only [dispatch,e,ne_eq,not_true_eq_false,Nat.not_le_of_lt room,c,Bool.false_eq_true,
      Nat.not_lt_of_ge size,Nat.not_lt_of_ge fuel,or_self,↓reduceIte,price,after]
    cases KInvoke.engine j.q.input j.q.code <;> exact ⟨rfl,rfl,rfl⟩

inductive Lane where
  | idle (s : State)
  | prepared (j : Job)
  | committed (j : Job)
  | granted (j : Job)

def Lane.disk : Lane → State
  | .idle s => s
  | .prepared j => ⟨j.a,j.a,j.after⟩
  | .committed j => ⟨j.after,j.a,j.after⟩
  | .granted j => settled j.after

inductive Action where
  | reject (f : Frame)
  | prepare (j : Job)
  | commit
  | grant (j : Job)
  | finish (j : Job) (r : Response) (delivered : Bool)
  | error (j : Job)
  | restart (before after : State)
  | recover

/-- The only restriction at restart: preserve *both* anchor endpoints.
There is deliberately no condition on the restored database contents. -/
def Action.Nonrollback : Action → Prop
  | .restart s t => t.old = s.old ∧ t.next = s.next
  | _ => True

/-- One local lock holder. `error` abandons a grant without a completed call.
`finish` records a compiled call or cancellation even when its reply is lost. -/
inductive Move : Nat → Lane → Action → Lane → Prop where
  | reject {a f} (no : Refuse a f) :
      Move f.owner (.idle (settled a)) (.reject f) (.idle (settled a))
  | prepare (j : Job) : Move j.f.owner (.idle (settled j.a)) (.prepare j) (.prepared j)
  | commit (j : Job) : Move j.f.owner (.prepared j) .commit (.committed j)
  | grant (j : Job) : Move j.f.owner (.committed j) (.grant j) (.granted j)
  | finish {j : Job} {out} (call : KTrace.Call j.a j.q out) (delivered : Bool) :
      Move j.f.owner (.granted j) (.finish j out.1 delivered) (.idle (settled j.after))
  | error (j : Job) : Move j.f.owner (.granted j) (.error j) (.idle (settled j.after))
  | restart (i : Nat) (x : Lane) (s : State) : Move i x (.restart x.disk s) (.idle s)
  | recover (i : Nat) {s : State} (endpoint : s.db = s.old ∨ s.db = s.next) :
      Move i (.idle s) .recover (.idle (settled s.db))

/-- This also includes a quiet crash at *any* phase by taking `db = x.disk.db`. -/
theorem offline (i : Nat) (x : Lane) (db : Account) :
    let t := {x.disk with db}
    Move i x (.restart x.disk t) (.idle t) ∧ Action.Nonrollback (.restart x.disk t) :=
  ⟨.restart _ _ _,rfl,rfl⟩

theorem Move.recovered {i x y} (h : Move i x .recover y) :
    (x.disk.db = x.disk.old ∨ x.disk.db = x.disk.next) ∧ y = .idle (settled x.disk.db) := by
  cases h with
  | recover _ eq => exact ⟨eq,rfl⟩

/-- No recovery, admission or call from a mismatched offline image. The
only possible next move is another restart, still subject to Nonrollback. -/
theorem Move.quarantined {i x e y s} (h : Move i x e y) (cold : x = .idle s)
    (old : s.db ≠ s.old) (next : s.db ≠ s.next) :
    ∃ t, e = .restart s t ∧ y = .idle t := by
  cases h with
  | reject | prepare => cases cold; exact False.elim (old rfl)
  | commit | grant | finish | error => contradiction
  | restart => subst x; exact ⟨_,rfl,rfl⟩
  | recover _ eq => cases cold; exact False.elim (eq.elim old next)

/-- Restoring just an obsolete DB cannot even recover a settled grant. -/
theorem stale_restore (i : Nat) (j : Job) {db : Account} (stale : db.epoch ≤ j.a.epoch) :
    ¬ ∃ t, Move i (.idle ⟨db,j.after,j.after⟩) .recover t := by
  have different : db ≠ j.after := by
    intro h; rw [h] at stale
    exact Nat.not_succ_le_self _ stale
  rintro ⟨_,h⟩
  exact different (h.recovered.1.elim id id)

/-- Interpret the retained pre-charge account as a logical input to the
wire session. At actual call time the *post*-charge anchor is already settled. -/
theorem Move.finish_spec {i x j r delivered y} (h : Move i x (.finish j r delivered) y)
    (b : Bank) (before : b i = j.a) :
    i = j.q.owner ∧ x.disk = settled j.after ∧ y.disk = x.disk ∧
    KTrace.Call j.a j.q (r,j.after) ∧
    KServiceSession.Step b j.f r (KTrace.update b j.q j.after) ∧
    KServiceLedger.charge j.q r = price j.q ∧ KServiceLedger.tickets r = 1 := by
  cases h with
  | @finish j out call =>
    have own := (Frame.bounds j.decoded).1
    obtain ⟨eq,c,t⟩ := j.ledger call
    refine ⟨own.symm,rfl,rfl,?_,?_,c,t⟩
    · rw [← eq]; exact call
    · rw [← eq]
      exact .decoded j.decoded (out := out) (by rw [own,before]; exact call)

/-- Each approval binds the entire decoded request to its reservation. -/
def Action.approval : Action → Option (Request × Nat)
  | .grant j => some (j.q,price j.q)
  | _ => none

def ticket (p : Request × Nat) : Nat × Nat := (p.1.epoch,p.2)

/-- Derive an anchor transition. A read-only boundary is represented by
`restore` of the unchanged DB, not by a grant or a new authorization. -/
theorem Move.protocol {i x e y} (h : Move i x e y) (keep : e.Nonrollback) :
    KReservation.Step x.disk (e.approval.map ticket) y.disk := by
  cases h with
  | reject | finish | error => exact .restore _
  | prepare j => exact .prepare j.ready.2.2 j.ready.2.1
  | commit => exact .commit
  | grant j =>
    simp only [Action.approval,Option.map_some,ticket,j.ready.1]
    exact .grant j.ready.2.2
  | restart i x s =>
    have same : s = {x.disk with db := s.db} := by
      obtain ⟨a,b⟩ := keep
      cases s; simp only at a b ⊢; rw [← a,← b]
    rw [show (Lane.idle s).disk = {x.disk with db := s.db} from same]
    exact .restore _
  | recover _ endpoint => exact .recover endpoint

end FormLang.Sys.KServiceRecovery
