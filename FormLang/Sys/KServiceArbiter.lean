import FormLang.Sys.KServicePump

/-!
One input mailbox per trusted channel. An exhausted channel cannot stall its
peer. At most one completed poll can precede service of a continuously pending
eligible packet if at least two global credits remain. The bound is in polls,
not elapsed time. The caller must actually poll and preserve pending input.
-/
namespace FormLang.Sys.KServiceArbiter
open KService KServiceSession KServiceAdmission KServicePump

abbrev Mail := Bool → Option (List UInt8)

def attempt (s : State) (m : Mail) (i : Bool) : Option (Response × State) := do
  let bytes ← m i
  poll s ⟨i.toNat, bytes⟩

structure Delivery where
  channel : Bool
  reply : Response
  state : State

def select (s : State) (m : Mail) (turn : Bool) : Option Delivery :=
  match attempt s m turn with
  | some (r,t) => some ⟨turn,r,t⟩
  | none => (attempt s m (!turn)).map fun p => ⟨!turn,p.1,p.2⟩

def Eligible (s : State) (m : Mail) (i : Bool) : Prop :=
  m i ≠ none ∧ s.slots ≠ 0 ∧ s.credits.tenant i.toNat ≠ 0

theorem ready (s : State) (m : Mail) (i : Bool) :
    attempt s m i ≠ none ↔ Eligible s m i := by
  cases h : m i with
  | none => simp [Eligible,attempt,h]
  | some b =>
    by_cases e : s.credits.slots = 0 ∨ s.credits.tenant i.toNat = 0
    · rcases e with z | z <;> simp [Eligible,attempt,h,blocked,reserve,z,show s.slots = s.credits.slots from rfl]
    · simp [Eligible,attempt,h,blocked,reserve,show s.slots = s.credits.slots from rfl,not_or.mp e]

theorem idle (s : State) (m : Mail) (turn : Bool) :
    select s m turn = none ↔ ¬ Eligible s m turn ∧ ¬ Eligible s m (!turn) := by
  rw [← ready, ← ready]
  cases h : attempt s m turn <;> simp [select,h]

theorem selected {s m turn d} (h : select s m turn = some d) :
    ∃ bytes, m d.channel = some bytes ∧
      poll s ⟨d.channel.toNat,bytes⟩ = some (d.reply,d.state) := by
  have a : attempt s m d.channel = some (d.reply,d.state) := by
    unfold select at h
    cases e : attempt s m turn with
    | none =>
      rw [e] at h
      cases e' : attempt s m (!turn) with
      | none => simp [e'] at h
      | some p => simp [e'] at h; subst d; exact e'
    | some p => simp [e] at h; subst d; exact e
  cases e : m d.channel with
  | none => simp [attempt,e] at a
  | some bytes => exact ⟨bytes,rfl,by simpa [attempt,e] using a⟩

theorem priority {s m i} (ok : Eligible s m i) :
    ∃ d, select s m i = some d ∧ d.channel = i := by
  cases h : attempt s m i with
  | none => exact ((ready _ _ _).mpr ok h).elim
  | some p => exact ⟨⟨i,p.1,p.2⟩,by simp [select,h],rfl⟩

/-- Flip priority after delivery. A newly arrived peer packet cannot jump
before a waiting packet, even if the peer has replenished its mailbox. -/
theorem next {s m turn d i} (room : 2 ≤ s.slots) (ok : Eligible s m i)
    (h : select s m turn = some d) (other : d.channel ≠ i)
    (m' : Mail) (held : m' i = m i) :
    ∃ e, select d.state m' (!d.channel) = some e ∧ e.channel = i := by
  obtain ⟨_,_,p⟩ := selected h
  have charged := (correct p).1
  have ne : i.toNat ≠ d.channel.toNat := by
    cases i <;> cases he : d.channel <;> simp_all
  have flip : (!d.channel) = i := by cases i <;> cases he : d.channel <;> simp_all
  rw [flip]
  apply priority
  refine ⟨by rw [held]; exact ok.1, ?_⟩
  change d.state.credits.slots ≠ 0 ∧ _
  unfold reserve at charged
  split at charged
  · contradiction
  rw [← Option.some.inj charged]
  simp only [ne, ↓reduceIte]
  exact ⟨by change s.slots - 1 ≠ 0; omega, ok.2.2⟩

structure Controller where
  state : State
  turn : Bool

def tick (c : Controller) (m : Mail) : Option (Bool × Response × Controller) := do
  let d ← select c.state m c.turn
  return (d.channel,d.reply,⟨d.state,!d.channel⟩)

theorem delivers {c m j r t} (h : tick c m = some (j,r,t)) :
    t.turn = (!j) ∧ ∃ bytes, m j = some bytes ∧
    poll c.state ⟨j.toNat,bytes⟩ = some (r,t.state) := by
  cases e : select c.state m c.turn with
  | none => simp [tick,e] at h
  | some d =>
    simp [tick,e] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨rfl,selected e⟩

theorem bounded {c m i} (room : 2 ≤ c.state.slots) (ok : Eligible c.state m i) :
    ∃ j r t, tick c m = some (j,r,t) ∧
      (j = i ∨ ∀ m' : Mail, m' i = m i → ∃ v u, tick t m' = some (i,v,u)) := by
  cases e : select c.state m c.turn with
  | none =>
    obtain ⟨a,b⟩ := (idle _ _ _).mp e
    by_cases eq : c.turn = i
    · exact (a (eq.symm ▸ ok)).elim
    · have flip : (!c.turn) = i := by cases i <;> cases he : c.turn <;> simp_all
      exact (b (flip.symm ▸ ok)).elim
  | some d =>
    refine ⟨d.channel,d.reply,⟨d.state,!d.channel⟩,by simp [tick,e],?_⟩
    by_cases eq : d.channel = i
    · exact .inl eq
    right
    intro m' held
    obtain ⟨v,hv,hi⟩ := next room ok e eq m' held
    exact ⟨v.reply,⟨v.state,!v.channel⟩,by simp [tick,hv,hi]⟩

end FormLang.Sys.KServiceArbiter
