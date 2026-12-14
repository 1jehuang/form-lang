import FormLang.Sys.KServiceMailbox

/-! Progress in serialized mailbox histories. The caller must supply two polls,
not merely let time pass. A commit need not be a successful computation. -/
namespace FormLang.Sys.KServiceMailbox
open KServiceABI KServiceArbiter

/-- The next poll commits this exact pending input and publishes its reply. -/
def Commits (d : Device) (i : Bool) (x : Input) : Prop :=
  slot d i = .pending x ∧ ∃ p t, advance d.words (inbox d) = some (i,p,t) ∧
    read (act d .poll) i = some (ticket (act d .poll) i,p)

private theorem host_step {d i x} (h : slot d i = .pending x) {e : Event} (host : e ≠ .poll) :
    (act d e).words = d.words ∧ slot (act d e) i = .pending x := by
  have same (j v) (ne : i ≠ j) :
      (put d j v).words = d.words ∧ slot (put d j v) i = .pending x :=
    ⟨by cases j <;> rfl, (peer _ _ _ _ ne).trans h⟩
  cases e with
  | poll => contradiction
  | offer j y =>
    by_cases eq : i = j
    · subst j; simp [act,submit,h]
    cases a : slot d j <;> simp [act,submit,a,h] <;> exact same j _ eq
  | release j n =>
    by_cases eq : i = j
    · subst j; simp [act,ack,read,h]
    cases a : read d j with
    | none => simp [act,ack,a,h]
    | some v => by_cases b : n = v.1 <;> simp [act,ack,a,b,h] <;> exact same j _ eq

theorem pending_preserved {d i x} (h : slot d i = .pending x) {es : List Event}
    (host : .poll ∉ es) :
    (es.foldl act d).words = d.words ∧ slot (es.foldl act d) i = .pending x := by
  induction es generalizing d with
  | nil => exact ⟨rfl,h⟩
  | cons e es ih =>
    simp only [List.mem_cons,not_or] at host
    obtain ⟨w,p⟩ := host_step h (Ne.symm host.1)
    obtain ⟨w',p'⟩ := ih p host.2
    exact ⟨w'.trans w,p'⟩

private theorem of_tick {d : Device} {i r c}
    (h : tick (unpack d.words) (mail (inbox d)) = some (i,r,c)) :
    ∃ p t, advance d.words (inbox d) = some (i,p,t) ∧ unpack t = c := by
  cases a : advance d.words (inbox d) with
  | none => rw [(KServiceABI.idle _ _).mp a] at h; contradiction
  | some v =>
    obtain ⟨j,p,t⟩ := v
    obtain ⟨_,_,step⟩ := exact_step a
    rw [h] at step
    cases step
    exact ⟨p,t,rfl,rfl⟩

/-- Arbitrary offers and releases can precede either poll. Publication is
witnessed at the committing poll, since a later release can clear the reply. -/
theorem commits_within_two {d i x} (pending : slot d i = .pending x)
    (room : 2 ≤ d.words.slots.toNat) (tenant : 0 < (ticket d i).toNat)
    {pre mid : List Event} (first : .poll ∉ pre) (second : .poll ∉ mid) :
    Commits (pre.foldl act d) i x ∨
    Commits (mid.foldl act (act (pre.foldl act d) .poll)) i x := by
  let a := pre.foldl act d
  obtain ⟨w,p⟩ : a.words = d.words ∧ slot a i = .pending x := pending_preserved pending first
  have ok : Eligible (unpack a.words).state (mail (inbox a)) i := by
    refine ⟨by simp [mail,inbox,p], ?_, ?_⟩
    · rw [w]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) room)
    · rw [w]; cases i <;> exact Nat.ne_of_gt tenant
  have space : 2 ≤ (unpack a.words).state.slots := by rw [w]; exact room
  obtain ⟨j,r,c,h,next⟩ := KServiceArbiter.bounded (c := unpack a.words) space ok
  obtain ⟨q,t,step,eq⟩ := of_tick h
  by_cases same : j = i
  · subst j; exact .inl ⟨p,q,t,step,published step⟩
  have still : slot (service a) i = .pending x := by
    rw [service,step]; exact (peer _ _ _ _ (Ne.symm same)).trans p
  let b := mid.foldl act (service a)
  obtain ⟨wb,pb⟩ : b.words = (service a).words ∧ slot b i = .pending x :=
    pending_preserved still second
  have words : unpack b.words = c := by
    rw [wb,service,step]; cases j <;> exact eq
  obtain ⟨_,_,h'⟩ := next.resolve_left same (mail (inbox b)) (by simp [mail,inbox,pb,p])
  rw [← words] at h'
  obtain ⟨q',t',step',_⟩ := of_tick h'
  exact .inr ⟨pb,q',t',step',published step'⟩

end FormLang.Sys.KServiceMailbox
