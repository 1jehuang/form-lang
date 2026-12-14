import FormLang.Sys.KServiceAdmission

/-!
Two trusted input channels, one volatile lifetime. `poll` returns none for
backpressure (including unknown channels), not for a rejected packet. Retain
only the new State before publishing the reply. No history, packet buffer or
chain of functional map updates is needed between polls. This is executable
Lean, not a proof that a device implements trusted channels or atomic writes.
-/
namespace FormLang.Sys.KServicePump
open KService KServiceSession KServiceAdmission

structure State where
  slots : Nat
  aSlots : Nat
  bSlots : Nat
  a : Account
  b : Account
  deriving Repr, DecidableEq

def State.bank (s : State) : Bank
  | 0 => s.a
  | 1 => s.b
  | _ => ⟨0,0⟩

def State.credits (s : State) : Credits :=
  ⟨s.slots, fun | 0 => s.aSlots | 1 => s.bSlots | _ => 0⟩

private def serve (s : Bank) (f : Frame) : Response × Bank :=
  match f.decode with
  | none => (.rejected, s)
  | some q => applyOne KInvoke.engine s q

def poll (s : State) (f : Frame) : Option (Response × State) := do
  let c ← reserve s.credits f.owner
  let (r, t) := serve s.bank f
  return (r, ⟨c.slots, c.tenant 0, c.tenant 1, t 0, t 1⟩)

private theorem serves (s : Bank) (f : Frame) : Step s f (serve s f).1 (serve s f).2 := by
  obtain ⟨r,t,h⟩ := Step.total s f
  have eq : (r,t) = serve s f := h.refines
  rw [← eq]; exact h

theorem blocked (s : State) (f : Frame) : poll s f = none ↔ reserve s.credits f.owner = none := by
  cases h : reserve s.credits f.owner <;> simp [poll, h]

theorem correct {s f r t} (ok : poll s f = some (r,t)) :
    reserve s.credits f.owner = some t.credits ∧ Step s.bank f r t.bank := by
  cases e : reserve s.credits f.owner with
  | none => rw [(blocked s f).mpr e] at ok; contradiction
  | some c =>
    simp only [poll, e, pure] at ok
    obtain ⟨rfl,rfl⟩ := ok
    have outside (n : Nat) : c.tenant (n+2) = 0 := by
      unfold reserve at e
      split at e
      · contradiction
      cases e; simp [State.credits]
    have same (n : Nat) : (serve s.bank f).2 (n+2) = ⟨0,0⟩ := by
      have ne : n+2 ≠ f.owner := by
        intro h
        rw [← h] at e
        simp [reserve, State.credits] at e
      cases h : f.decode with
      | none => simp [serve, h, State.bank]
      | some q => simp [serve, h, applyOne, (Frame.bounds h).1, ne, State.bank]
    constructor
    · congr 1
      cases c
      congr 1
      funext i
      match i with
      | 0 | 1 => rfl
      | n+2 => exact outside n
    · have eq : (State.mk c.slots (c.tenant 0) (c.tenant 1)
          ((serve s.bank f).2 0) ((serve s.bank f).2 1)).bank = (serve s.bank f).2 := by
        funext i
        match i with
        | 0 | 1 => rfl
        | n+2 => exact (same n).symm
      rw [eq]; exact serves _ _

/-- Finite driver for testing the one-frame interface. The caller keeps the
unconsumed suffix and routes each response to the named channel. -/
def drive (s : State) : List Frame → List (Nat × Response) × State × List Frame
  | [] => ([], s, [])
  | f :: fs => match poll s f with
    | none => ([], s, f :: fs)
    | some (r,t) =>
      let tail := drive t fs
      ((f.owner,r) :: tail.1, tail.2)

theorem refines (s : State) (fs : List Frame) :
    let out := drive s fs
    let w := intake s.credits fs
    out.2.2 = w.pending ∧ out.2.1.credits = w.left ∧
      Run s.bank w.admitted out.1 out.2.1.bank := by
  induction fs generalizing s with
  | nil => exact ⟨rfl,rfl,.nil _⟩
  | cons f fs ih =>
    cases h : poll s f with
    | none =>
      simp only [drive, h, intake, (blocked _ _).mp h]
      exact ⟨trivial,trivial,.nil _⟩
    | some p =>
      obtain ⟨r,t⟩ := p
      obtain ⟨charged, step⟩ := correct h
      obtain ⟨pending, left, run⟩ := ih t
      simp only [drive, h, intake, charged]
      exact ⟨pending, left, .cons step run⟩

def Fits (s : State) : Prop :=
  s.slots < 2^64 ∧ ∀ i, s.credits.tenant i < 2^64 ∧
    (s.bank i).epoch < 2^64 ∧ (s.bank i).fuel < 2^64

theorem poll_fits {s f r t} (ok : poll s f = some (r,t)) (fit : Fits s) : Fits t := by
  obtain ⟨charged, step⟩ := correct ok
  have less : t.credits.slots ≤ s.credits.slots ∧
      ∀ i, t.credits.tenant i ≤ s.credits.tenant i := by
    unfold reserve at charged
    split at charged
    · contradiction
    rw [← Option.some.inj charged]
    exact ⟨Nat.sub_le _ _, fun i => by dsimp; split <;> omega⟩
  refine ⟨Nat.lt_of_le_of_lt less.1 fit.1, fun i => ?_⟩
  obtain ⟨limit, epoch, fuel⟩ := fit.2 i
  refine ⟨Nat.lt_of_le_of_lt (less.2 i) limit, ?_⟩
  have bank := congrArg Prod.snd step.refines
  cases h : f.decode with
  | none => simp only [h] at bank; rw [bank]; exact ⟨epoch,fuel⟩
  | some q =>
    simp only [h] at bank
    rw [bank]
    simp only [applyOne]
    split
    · next eq =>
        subst i
        refine ⟨?_, Nat.lt_of_le_of_lt (budget _ _ _).1 fuel⟩
        unfold dispatch
        split
        · exact epoch
        next room => split <;> try split
                     all_goals simp only; omega
    · exact ⟨epoch,fuel⟩

theorem drive_fits {s} (fs : List Frame) (fit : Fits s) : Fits (drive s fs).2.1 := by
  induction fs generalizing s with
  | nil => exact fit
  | cons f fs ih =>
    cases h : poll s f with
    | none => simpa [drive, h] using fit
    | some p =>
      obtain ⟨r,t⟩ := p
      simpa [drive, h] using ih (poll_fits h fit)

end FormLang.Sys.KServicePump
