import FormLang.Sys.KServiceRecovery

/-!
# Reservation and execution histories across restarts

Every phase boundary can be interleaved with arbitrary traffic from other
owners. Only the selected owner needs a protected anchor. `grants` counts
all settled authorizations, `completed` counts the actual call ledger even
for lost replies. Unmatched grants and silent recovery of a committed DB
explain why the final balance is an inequality rather than an equality.
-/
namespace FormLang.Sys.KServiceRecovery
open KService KReservation

abbrev World := Nat → Lane
abbrev Event := Nat × Action

def put (s : World) (i : Nat) (x : Lane) : World := fun k => if k = i then x else s k

def bank (s : World) : Bank := fun k => (s k).disk.old

inductive Run : World → List Event → World → Prop where
  | nil (s) : Run s [] s
  | cons {s : World} {i x e y es t} (here : s i = x) (move : Move i x e y)
      (rest : Run (put s i y) es t) : Run s ((i,e) :: es) t

def Nonrollback (i : Nat) (es : List Event) := ∀ e ∈ es, i = e.1 → e.2.Nonrollback

def Action.completion : Action → Option (Request × Nat)
  | .finish j r _ => some (j.q,KServiceLedger.charge j.q r)
  | _ => none

def Lane.pending : Lane → List (Request × Nat)
  | .granted j => [(j.q,price j.q)]
  | _ => []

private def entries (get : Action → Option (Request × Nat)) (i : Nat) (es : List Event) :=
  es.flatMap fun e => if i = e.1 then (get e.2).toList else []

def grants := entries Action.approval
def completed := entries Action.completion

/-- Erase peer events but keep all owner crash/restore steps, including
abandoned pending DB writes. Derive the existing durable history. -/
theorem Run.project {s es t i} (run : Run s es t) (keep : Nonrollback i es) :
    History (s i).disk ((grants i es).map ticket) (t i).disk := by
  induction run with
  | nil => exact .nil _
  | @cons s k x e y es t here move _ ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp keep
    specialize ih rest
    by_cases same : i = k
    · subst k
      have p := move.protocol (head rfl)
      rw [here]
      simp only [put,↓reduceIte] at ih
      simp only [grants,entries,List.flatMap_cons,↓reduceIte]
      cases h : e.approval with
      | none => rw [h] at p; exact .silent p ih
      | some a => rw [h] at p; exact .grant p ih
    · simpa [put,same,grants,entries] using ih

private theorem bind {i x e y xs ys} (move : Move i x e y)
    (rest : xs.Sublist (y.pending ++ ys)) :
    (e.completion.toList ++ xs).Sublist (x.pending ++ (e.approval.toList ++ ys)) := by
  cases move with
  | reject | prepare | commit | grant | recover => exact rest
  | error => exact .cons _ rest
  | restart => exact List.sublist_append_of_sublist_right rest
  | @finish j out call =>
    simp only [Action.completion,(j.ledger call).2.1]
    exact .cons_cons _ rest

/-- No completion can be paid for by a different payload, a future grant,
or a grant already consumed by a prior call. Include a possible live grant
at both cuts so the statement applies to every prefix and suffix. -/
theorem Run.binding {s es t} (run : Run s es t) (i : Nat) :
    (completed i es ++ (t i).pending).Sublist ((s i).pending ++ grants i es) := by
  induction run with
  | nil => simp [completed,grants,entries]
  | @cons s k x e y es t here move _ ih =>
    by_cases same : i = k
    · subst k
      simp only [put,↓reduceIte] at ih
      simp only [here,completed,grants,entries,List.flatMap_cons,↓reduceIte,List.append_assoc]
      exact bind move ih
    · simpa [put,same,completed,grants,entries] using ih

theorem Run.cut {s xs ys t} (run : Run s (xs ++ ys) t) :
    ∃ u, Run s xs u ∧ Run u ys t := by
  induction xs generalizing s with
  | nil => exact ⟨_,.nil _,run⟩
  | cons e xs ih =>
    cases run with
    | cons here move rest =>
      obtain ⟨_,left,right⟩ := ih rest
      exact ⟨_,.cons here move left,right⟩

/-- At any completed call the exact request and ledger charge occur in a
strictly earlier grant. The post-call logical session bank already exists on
the protected anchor *before* the guest runs. No reply-delivery premise. -/
theorem Run.prepaid {s xs ys t i j r sent}
    (run : Run s (xs ++ (i,.finish j r sent) :: ys) t) (start : (s i).pending = []) :
    (j.q,KServiceLedger.charge j.q r) ∈ grants i xs ∧
    ∃ u, Run s xs u ∧ (u i).disk = settled j.after ∧ KTrace.Call j.a j.q (r,j.after) ∧
      KServiceSession.Step (fun k => if k = i then j.a else bank u k) j.f r (bank u) := by
  obtain ⟨u,front,back⟩ := run.cut
  cases back with
  | cons here move _ =>
    let b : Bank := fun k => if k = i then j.a else bank u k
    obtain ⟨own,disk,_,call,step,c,_⟩ := move.finish_spec b (by simp [b])
    have ready : u i = .granted j := by rw [here]; cases move; rfl
    have paid : (u i).disk = settled j.after := by rw [here,disk]
    refine ⟨?_,u,front,paid,call,?_⟩
    · have bound := front.binding i
      rw [start,List.nil_append,ready] at bound
      rw [c]
      exact bound.subset (List.mem_append_right _ (List.mem_cons_self ..))
    · have eq : KTrace.update b j.q j.after = bank u := by
        funext k
        by_cases same : k = i
        · subst k; simp [KTrace.update,← own,bank,paid,settled]
        · simp [KTrace.update,← own,b,same]
      rw [eq] at step; exact step

private theorem sum_le {xs ys : List Nat} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

/-- Chronological no replay and per-owner total fuel bound. Rejections
never grant. Cancellation still consumes an epoch. Invalid code still costs
its submitted length. Errors, lost replies and restarts cannot refund grants. -/
theorem Run.safety {s es t i a} (run : Run s es t) (start : s i = .idle (settled a))
    (keep : Nonrollback i es) :
    (completed i es).Sublist (grants i es) ∧
    (grants i es).Pairwise (fun x y => x.1.epoch < y.1.epoch) ∧
    (completed i es).Pairwise (fun x y => x.1.epoch < y.1.epoch) ∧
    ((completed i es).map Prod.snd).sum ≤ ((grants i es).map Prod.snd).sum ∧
    ((grants i es).map Prod.snd).sum + (bank t i).fuel ≤ a.fuel := by
  have p := run.project keep
  have bound := run.binding i
  rw [start] at p bound
  have sub : (completed i es).Sublist (grants i es) :=
    (List.sublist_append_left ..).trans bound
  obtain ⟨_,order,fuel⟩ := KReservation.safety p ⟨Nat.le_refl _,Nat.le_refl _⟩
  rw [List.pairwise_map] at order
  rw [List.map_map] at fuel
  exact ⟨sub,order,order.sublist sub,sum_le (sub.map _),fuel⟩

private theorem advance {s t event} (step : KReservation.Step s event t) (o : Ordered s) :
    Ordered t ∧ s.old.epoch + event.toList.length ≤ t.old.epoch ∧
    (s.next.epoch < 2^64 → t.next.epoch < 2^64) := by
  cases step with
  | restore | commit => exact ⟨o,Nat.le_refl _,id⟩
  | prepare => simp [Ordered,settled,debit]; omega
  | grant => simp [Ordered,settled,debit]
  | recover eq =>
    have le := o.1
    rcases eq with e|e <;> simp [Ordered,settled,e] <;> omega

private theorem epochs {s t es} (hist : History s es t) (o : Ordered s) :
    Ordered t ∧ s.old.epoch + es.length ≤ t.old.epoch ∧
    (s.next.epoch < 2^64 → t.next.epoch < 2^64) := by
  induction hist with
  | nil => exact ⟨o,Nat.le_refl _,id⟩
  | silent step _ ih | grant step _ ih =>
    obtain ⟨ord,le,room⟩ := advance step o
    obtain ⟨final,bound,fit⟩ := ih ord
    refine ⟨final,?_,fun h => fit (room h)⟩
    simp at le ⊢; omega

/-- Even the pending anchor fits. An arbitrary offline DB is not trusted and
need not fit until recovery establishes an endpoint match. -/
theorem Run.bounds {s es t i a} (run : Run s es t) (start : s i = .idle (settled a))
    (keep : Nonrollback i es) (epoch : a.epoch < 2^64) (fuel : a.fuel < 2^64) :
    a.epoch + (grants i es).length ≤ (bank t i).epoch ∧
    Ordered (t i).disk ∧ (t i).disk.next.epoch < 2^64 ∧ (bank t i).fuel < 2^64 := by
  have hist := run.project keep
  rw [start] at hist
  obtain ⟨o,le,fit⟩ := epochs hist ⟨Nat.le_refl _,Nat.le_refl _⟩
  rw [List.length_map] at le
  have used := (run.safety start keep).2.2.2.2
  exact ⟨le,o,fit epoch,by omega⟩

/-- From the instant of publication, even a different payload with that or
an earlier epoch must be declined. If the restored DB does not match, the
lane cannot serve at all. No assumption that the first call completed. -/
theorem Run.no_replay {s es t} {j : Job} {f : KServiceSession.Frame} {q}
    (run : Run s es t) (paid : (s j.f.owner).disk = settled j.after)
    (keep : Nonrollback j.f.owner es) (same : f.owner = j.f.owner)
    (ok : f.decode = some q) (old : q.epoch ≤ j.q.epoch) :
    Refuse (bank t f.owner) f ∧ KServiceSession.Step (bank t) f .rejected (bank t) ∧
    (bank t f.owner).fuel + price j.q ≤ j.a.fuel := by
  have hist := run.project keep
  rw [paid] at hist
  have o : Ordered (settled j.after) := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have le := (epochs hist o).2.1
  have fuel := (KReservation.safety hist o).2.2
  obtain ⟨cost,epoch,_⟩ := j.debited
  simp only [settled] at le fuel
  have no : Refuse (bank t f.owner) f := by
    apply (refused ok).mpr
    left; rw [same,bank]; omega
  exact ⟨no,no.session,by rw [same,bank]; omega⟩

theorem Run.append {s xs u ys t} (first : Run s xs u) (rest : Run u ys t) :
    Run s (xs ++ ys) t := by
  induction first with
  | nil => exact rest
  | cons here move _ ih => exact .cons here move (ih rest)

def initial (b : Bank) : World := fun i => .idle (settled (b i))

def attempt (j : Job) (r : Response) (sent : Bool) : List Event :=
  [(j.f.owner,.prepare j),(j.f.owner,.commit),(j.f.owner,.grant j),
   (j.f.owner,.finish j r sent)]

private theorem overwrite (s : World) (i : Nat) (x y : Lane) :
    put (put s i x) i y = put s i y := by
  funext k; by_cases h : k = i <;> simp [put,h]

theorem granted {s : World} (j : Job) (start : s j.f.owner = .idle (settled j.a))
    {out} (call : KTrace.Call j.a j.q out) (sent : Bool) :
    Run s (attempt j out.1 sent) (put s j.f.owner (.idle (settled j.after))) := by
  refine .cons start (.prepare j) (.cons (by simp [put]) (.commit j)
    (.cons (by simp [put]) (.grant j) (.cons (by simp [put]) (.finish call sent) ?_)))
  simp only [overwrite]; exact .nil _

def submission : Event → Option KServiceSession.Frame
  | (_, .prepare j) => some j.f
  | (_, .reject f) => some f
  | _ => none

def reply : Event → Option (Nat × Response)
  | (i, .finish _ r true) => some (i,r)
  | (i, .reject _) => some (i,.rejected)
  | _ => none

private theorem realize_step {b f r t} (step : KServiceSession.Step b f r t) :
    ∃ es, Run (initial b) es (initial t) ∧ es.filterMap submission = [f] ∧
      es.filterMap reply = [(f.owner,r)] ∧ ∀ i, Nonrollback i es := by
  by_cases no : Refuse (b f.owner) f
  · obtain ⟨response,balance⟩ := Prod.mk.inj (step.refines.trans no.session.refines.symm)
    subst r; subst t
    refine ⟨[(f.owner,.reject f)],.cons rfl (.reject no) ?_,rfl,rfl,
      by simp [Nonrollback,Action.Nonrollback]⟩
    have eq : put (initial b) f.owner (.idle (settled (b f.owner))) = initial b := by
      funext k; by_cases h : k = f.owner <;> simp [initial,put,h]
    rw [eq]; exact .nil _
  cases step with
  | malformed bad => exact False.elim (no (malformed bad))
  | @decoded q out ok call =>
    have own := (KServiceSession.Frame.bounds ok).1
    have ready : Eligible (b q.owner) q := by
      rw [refused ok] at no
      rw [own,Eligible]; omega
    let j : Job := ⟨b q.owner,f,q,ok,ready⟩
    have run := granted (s := initial b) j (by simp [initial,j,own]) call true
    have eq : put (initial b) f.owner (.idle (settled j.after)) =
        initial (KTrace.update b q out.2) := by
      funext k
      rw [(j.ledger call).1]
      by_cases h : k = f.owner <;> simp [initial,put,KTrace.update,own,h]
    exact ⟨attempt j out.1 true,eq ▸ run,rfl,rfl,by simp [Nonrollback,attempt,Action.Nonrollback]⟩

/-- Conversely, every ordinary wire session admits a durable
realization with the very same frames, receipts, and final ledger. -/
theorem realize {b fs rs t} (session : KServiceSession.Run b fs rs t) :
    ∃ es, Run (initial b) es (initial t) ∧ es.filterMap submission = fs ∧
      es.filterMap reply = rs ∧ ∀ i, Nonrollback i es := by
  induction session with
  | nil => exact ⟨[],.nil _,rfl,rfl,by simp [Nonrollback]⟩
  | cons step _ ih =>
    obtain ⟨xs,front,input,output,stable⟩ := realize_step step
    obtain ⟨ys,tail,inputs,outputs,kept⟩ := ih
    refine ⟨xs ++ ys,front.append tail,by simp [input,inputs],by simp [output,outputs],?_⟩
    intro i e mem
    exact (List.mem_append.mp mem).elim (stable i e) (kept i e)

/-- The first opcode fails. All three bytes are spent before execution.
The reply is dropped, the lane restarts, and only the rejection of the
retry is delivered. This constructs a compiled call, not a mock engine. -/
theorem lost_invalid :
    ∃ (j : Job) (es : List Event) (t : World),
      j.q = ⟨7,0,0,[255,1,2],false⟩ ∧
      es = attempt j .invalid false ++ [(7,.restart (settled j.after) (settled j.after)),
        (7,.recover),(7,.reject j.f)] ∧
      Run (initial fun _ => ⟨0,3⟩) es t ∧ Nonrollback 7 es ∧
      completed 7 es = [(j.q,3)] ∧ bank t 7 = ⟨1,0⟩ ∧ es.filterMap reply = [(7,.rejected)] := by
  let q : Request := ⟨7,0,0,[255,1,2],false⟩
  let j : Job := ⟨⟨0,3⟩,KServiceSession.frame q,q,
    Wire.decode_encode q ⟨by decide,by decide⟩,rfl,by decide,by decide⟩
  let s := initial fun _ => ⟨0,3⟩
  let d := settled j.after
  let t := put s 7 (.idle d)
  let suffix : List Event := [(7,.restart d d),(7,.recover),(7,.reject j.f)]
  have front : Run s (attempt j .invalid false) t := by
    obtain ⟨out,call⟩ := KTrace.Call.total j.a j.q
    have result : out.1 = .invalid := by rw [call.refines]; rfl
    rw [← result]; exact granted j rfl call false
  have refusedAgain : Refuse j.after j.f := (refused j.decoded).mpr (.inl (by decide))
  have tail : Run t suffix t := by
    refine .cons (by simp [t,put]) (.restart 7 (.idle d) d)
      (.cons (by simp [put]) (.recover 7 (s := d) (.inl rfl))
        (.cons (by simp [put,d,settled]) (.reject refusedAgain) ?_))
    simp only [t,overwrite]; exact .nil _
  refine ⟨j,_,t,rfl,rfl,front.append tail,?_,rfl,rfl,rfl⟩
  simp [Nonrollback,attempt,Action.Nonrollback]

/-- The independent anchor matters: restoring *both* stores after a call
admits a second execution of precisely that request. -/
theorem rollback_replays (j : Job) :
    ∃ es t, Run (initial fun _ => j.a) es t ∧ ¬ Nonrollback j.f.owner es ∧
      completed j.f.owner es = [(j.q,price j.q),(j.q,price j.q)] := by
  let s := initial fun _ => j.a
  let t := put s j.f.owner (.idle (settled j.after))
  let reset : Event := (j.f.owner,.restart (settled j.after) (settled j.a))
  obtain ⟨out,call⟩ := KTrace.Call.total j.a j.q
  have first : Run s (attempt j out.1 true) t := granted j rfl call true
  have reboot : Run t [reset] s := by
    refine .cons (by simp [t,put]) (.restart _ (.idle (settled j.after)) (settled j.a)) ?_
    have eq : put t j.f.owner (.idle (settled j.a)) = s := by
      funext k; by_cases same : k = j.f.owner <;> simp [t,s,initial,put,same]
    rw [eq]; exact .nil _
  refine ⟨_,t,(first.append reboot).append first,?_,?_⟩
  · intro keep
    have eq := (keep reset (by simp) rfl).1
    exact Nat.succ_ne_self _ (congrArg Account.epoch eq.symm)
  · simp [completed,entries,attempt,Action.completion,reset,(j.ledger call).2.1]

end FormLang.Sys.KServiceRecovery
