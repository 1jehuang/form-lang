import FormLang.Sys.KServiceABI

/-!
Exclusive, serialized transitions within one uptime. Each trusted channel has
one slot. A response stays readable until acknowledged with the matching
channel-local attempt counter. No replenishment or counter reset is allowed.
The counter is for correlation, not authentication. This model requires an
atomic commit of the retained words and the selected slot.
-/
namespace FormLang.Sys.KServiceMailbox
open KServiceABI KServiceArbiter KServiceSession

abbrev Reply := UInt8 × UInt8
inductive Slot where
  | empty
  | pending (input : Input)
  | ready (reply : Reply)

structure Device where
  words : Words
  a : Slot
  b : Slot

def slot (d : Device) (i : Bool) := if i then d.b else d.a

def put (d : Device) (i : Bool) (v : Slot) : Device :=
  if i then {d with b := v} else {d with a := v}

@[simp] theorem written (d i v) : slot (put d i v) i = v := by cases i <;> rfl

theorem peer (d i j v) (ne : j ≠ i) : slot (put d i v) j = slot d j := by
  cases i <;> cases j <;> first | rfl | contradiction

def submit (d : Device) (i : Bool) (x : Input) : Option Device :=
  match slot d i with
  | .empty => some (put d i (.pending x))
  | _ => none

def inbox (d : Device) : Inbox := fun i => match slot d i with
  | .pending x => some x
  | _ => none

def ticket (d : Device) (i : Bool) := if i then d.words.bSlots else d.words.aSlots

def read (d : Device) (i : Bool) : Option (UInt64 × Reply) :=
  match slot d i with
  | .ready p => some (ticket d i,p)
  | _ => none

def ack (d : Device) (i : Bool) (n : UInt64) : Option Device := do
  let (t,_) ← read d i
  if n = t then return put d i .empty else none

def service (d : Device) : Device :=
  match advance d.words (inbox d) with
  | none => d
  | some (i,p,t) => put {d with words := t} i (.ready p)

theorem source {d i p t} (ok : advance d.words (inbox d) = some (i,p,t)) :
    ∃ x, slot d i = .pending x ∧ mail (inbox d) i = some x.bytes := by
  obtain ⟨_,_,step⟩ := exact_step ok
  obtain ⟨_,_,src,_⟩ := delivers step
  cases e : slot d i <;> simp [mail,inbox,e] at src ⊢

private theorem count (d : Device) (i : Bool) :
    (unpack d.words).state.credits.tenant i.toNat = (ticket d i).toNat := by cases i <;> rfl

theorem debit {d i p t} (ok : advance d.words (inbox d) = some (i,p,t)) (j : Bool) :
    (ticket (service d) j).toNat + (if j = i then 1 else 0) = (ticket d j).toNat := by
  obtain ⟨_,_,step⟩ := exact_step ok
  obtain ⟨_,_,_,poll⟩ := delivers step
  have charged := (KServicePump.correct poll).1
  have words : (service d).words = t := by cases i <;> simp [service,ok,put]
  rw [← count, ← count, words]
  unfold KServiceAdmission.reserve at charged
  split at charged
  · contradiction
  next h =>
    rw [← Option.some.inj charged]
    by_cases e : j = i
    · subst j; simp only [↓reduceIte]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (not_or.mp h).2)
    · have ne : j.toNat ≠ i.toNat := by cases j <;> cases i <;> simp_all
      simp [ne,e]

theorem published {d i p t} (ok : advance d.words (inbox d) = some (i,p,t)) :
    read (service d) i = some (ticket (service d) i,p) := by simp [read,service,ok]

theorem retry {d i n p} (h : read d i = some (n,p)) :
    read (service d) i = some (n,p) := by
  cases ok : advance d.words (inbox d) with
  | none => simpa [service,ok] using h
  | some v =>
    obtain ⟨j,q,t⟩ := v
    have ne : i ≠ j := by
      intro eq; subst j
      obtain ⟨_,src,_⟩ := source ok
      simp [read,src] at h
    have same : slot (service d) i = slot d i := by
      rw [service,ok]; exact peer _ _ _ _ ne
    have tk : ticket (service d) i = ticket d i := by
      apply UInt64.toNat_inj.mp
      simpa [ne] using debit ok i
    simpa only [read,same,tk] using h

theorem held {d i n p} (h : read d i = some (n,p)) (x : Input) (m : UInt64) :
    submit d i x = none ∧ (ack d i m = some (put d i .empty) ↔ m = n) ∧
    (m ≠ n → ack d i m = none) := by
  cases e : slot d i <;> simp [read,e] at h
  simp [submit,ack,read,e,h.1]

inductive Event where
  | offer (i : Bool) (x : Input)
  | release (i : Bool) (n : UInt64)
  | poll

/-- A failed offer or release has no effect. Callers needing the success
indicator use `submit` and `ack` directly. -/
def act (d : Device) : Event → Device
  | .offer i x => (submit d i x).getD d
  | .release i n => (ack d i n).getD d
  | .poll => service d

private theorem put_words (d i v) : (put d i v).words = d.words := by cases i <;> rfl

private theorem unchanged (d : Device) (e : Event) (h : e ≠ .poll) :
    (act d e).words = d.words := by
  cases e with
  | poll => contradiction
  | offer i x => cases a : slot d i <;> simp [act,submit,a,put_words]
  | release i n =>
    cases a : read d i with
    | none => simp [act,ack,a]
    | some v => by_cases eq : n = v.1 <;> simp [act,ack,a,eq,put_words]

theorem monotone (d : Device) (es : List Event) (i : Bool) :
    (ticket (es.foldl act d) i).toNat ≤ (ticket d i).toNat := by
  induction es generalizing d with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    refine Nat.le_trans (ih (act d e)) ?_
    by_cases he : e = .poll
    · subst e
      change (ticket (service d) i).toNat ≤ _
      cases ok : advance d.words (inbox d) with
      | none => simp [service,ok]
      | some p =>
        obtain ⟨j,q,t⟩ := p
        have debitEq := debit ok i
        omega
    · simp [ticket,unchanged d e he]

/-- Once this channel has committed another reply, any acknowledgement
using the previous counter fails, even after arbitrary further events. -/
theorem stale {d i p t} (ok : advance d.words (inbox d) = some (i,p,t)) (es : List Event) :
    ack (es.foldl act (service d)) i (ticket d i) = none := by
  have dec := debit ok i
  have le := monotone (service d) es i
  have ne : ticket d i ≠ ticket (es.foldl act (service d)) i := by
    simp only [↓reduceIte] at dec
    intro eq; rw [eq] at dec; omega
  cases e : slot (es.foldl act (service d)) i <;> simp [ack,read,e,ne]

/-- All mixed host/device histories erase to a sequence of actual ABI calls.
The traces below include only committed requests, not failed offers or reads. -/
theorem history (d : Device) (es : List Event) :
    ∃ fs rs, History d.words fs rs (es.foldl act d).words := by
  induction es generalizing d with
  | nil => exact ⟨[],[],.nil _⟩
  | cons e es ih =>
    obtain ⟨fs,rs,h⟩ := ih (act d e)
    by_cases he : e = .poll
    · subst e
      change History (service d).words _ _ _ at h
      cases ok : advance d.words (inbox d) with
      | none => rw [service,ok] at h; exact ⟨_,_,h⟩
      | some v =>
        obtain ⟨i,p,t⟩ := v
        obtain ⟨_,_,src⟩ := source ok
        obtain ⟨_,receipt,_⟩ := exact_step ok
        have eq : (service d).words = t := by simp [service,ok,put_words]
        rw [eq] at h
        exact ⟨_,_,.cons ok src receipt h⟩
    · rw [unchanged d e he] at h; exact ⟨_,_,h⟩

/-- No sequence of polls, offers or unrelated acknowledgements can evict
an unread reply or change its correlation value. -/
theorem retained {d i n p} (h : read d i = some (n,p)) (es : List Event)
    (keep : Event.release i n ∉ es) : read (es.foldl act d) i = some (n,p) := by
  induction es generalizing d with
  | nil => exact h
  | cons e es ih =>
    simp only [List.mem_cons, not_or] at keep
    refine ih ?_ keep.2
    have same (j v) (ne : i ≠ j) : read (put d j v) i = some (n,p) := by
      simpa only [read, peer d j i v ne, ticket, put_words] using h
    cases e with
    | poll => exact retry h
    | offer j x =>
      by_cases eq : i = j
      · subst j; simpa [act,(held h x n).1] using h
      cases a : slot d j <;> simp [act,submit,a,same j _ eq,h]
    | release j m =>
      by_cases eq : i = j
      · subst j
        have ne : m ≠ n := fun hm => keep.1 (by rw [hm])
        simpa [act,(held h .overflow m).2.2 ne] using h
      cases a : read d j with
      | none => simpa [act,ack,a] using h
      | some v =>
        by_cases b : m = v.1 <;> simp [act,ack,a,b,same j _ eq,h]

end FormLang.Sys.KServiceMailbox
