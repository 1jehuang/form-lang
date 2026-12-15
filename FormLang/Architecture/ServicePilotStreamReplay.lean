import FormLang.Architecture.ServicePilotStreamConsume
import FormLang.Architecture.ServicePilotChargedReplay
import FormLang.Architecture.ServicePilotRejectionDet

/-! A status stream and candidate bytes fix the serial result even when
running the same bytes under different timer plans. This is a
property of the indexed-stream model, not a latency independence claim. -/
namespace FormLang.Architecture.ServicePilotProbeStream
open Backend.X64 (XSt)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotProbeBoot (Plan)
open ServicePilotWireWindow (Bytes)
open ServicePilotWirePoll (Status console)
open ServicePilotCutBytes (rxBytes)
open ServicePilotRecurring (counter)
open ServicePilotReceiptHeader (diagnostic)
open ServicePilotFinalScan (Output)

variable {ram ram' : BootByteWalk.Bytes} {x x' b b' mid mid' y y' : XSt} {p p' : Plan}
  {f f' : Schedule} {plans plans' : Plans} {s : Status} {bs : Bytes}
  {r r' : ServicePilotWirePoll.Result} {n d n' d' : Nat} {o o' : Output}

theorem Result.wire_unique (h : Result ram x p b f plans s bs r mid y n d o)
    (k : Result ram' x' p' b' f' plans' s bs r' mid' y' n' d' o') : r = r' := by
  cases h with
  | parsed a =>
    cases k with
    | parsed b =>
      obtain ⟨_,rfl⟩ := a.wire.unique b.wire
      rfl
    | rejected b _ => cases a.wire.2.1.symm.trans b.rejected
  | rejected a _ =>
    cases k with
    | parsed b => cases b.wire.2.1.symm.trans a.rejected
    | rejected b _ =>
      obtain ⟨_,rfl,_,_,rfl⟩ := a.unique b
      rfl

/-- Neither the unseen bytes nor when TX failed can change the charges
once the bytes actually received are fixed. This includes a successful
window on one side: the other must have completed the same window. -/
theorem Result.events {bs' : Bytes} {s' : Status}
    (h : Result ram x p b f plans s bs r mid y n d o)
    (k : Result ram' x' p' b' f' plans' s' bs' r' mid' y' n' d' o')
    (same : rxBytes r.moved = rxBytes r'.moved) :
    ∃ es, ServicePilotProbeBoot.Run ram x p f plans es b mid y n d ∧
      ServicePilotProbeBoot.Run ram' x' p' f' plans' es b' mid' y' n' d' := by
  have iff : r.success = true ↔ r'.success = true := by rw [h.serial_iff,k.serial_iff,same]
  cases ok : r.success with
  | true =>
    obtain ⟨_,_,left,_,run⟩ := h.consumed ok
    obtain ⟨_,_,right,_,run'⟩ := k.consumed (iff.mp ok)
    rw [same] at left
    obtain ⟨rfl,_⟩ := left.unique right
    exact ⟨_,run,run'⟩
  | false =>
    have no : r'.success = false := by
      cases sent : r'.success with
      | false => rfl
      | true => cases ok.symm.trans (iff.mpr sent)
    obtain ⟨_,cut,bad⟩ := h.failure ok
    obtain ⟨_,cut',bad'⟩ := k.failure no
    rw [same] at cut
    obtain rfl := Option.some.inj (cut.symm.trans cut')
    exact ⟨_,bad.run,bad'.run⟩

/-- Agreement for fixed inputs even across different RAM, placements and
interrupt plans. Only the indexed status samples and RX bytes are shared.
In particular neither the whole raw state nor the physical time is public. -/
theorem Result.public_eq (h : Result ram x p b f plans s bs r mid y n d o)
    (k : Result ram' x' p' b' f' plans' s bs r' mid' y' n' d' o') :
    r = r' ∧ counter y = counter y' ∧
    diagnostic y r.success (console s r.next) = diagnostic y' r'.success (console s r'.next) ∧
    (o.reads,o.status) = (o'.reads,o'.status) ∧ ∀ q, q < 16 → o.out.r q = o'.out.r q := by
  obtain rfl := h.wire_unique k
  obtain ⟨_,a,b⟩ := h.events k rfl
  have same := a.body.count.trans b.body.count.symm
  have terminal := h.terminal
  rw [a.body.guard,← b.body.guard] at terminal
  refine ⟨rfl,same,?_,terminal.agree k.terminal⟩
  unfold counter at same
  unfold diagnostic
  rw [ServicePilotReceiptHeader.loaded_eq,ServicePilotReceiptHeader.loaded_eq,same]

/-- For a common returned probe state and schedule, actual received bytes
alone determine both charged states and both modeled work counts. -/
theorem Result.replay {bs' : Bytes} {s' : Status}
    (h : Result ram x p b f plans s bs r mid y n d o)
    (k : Result ram x p b f plans s' bs' r' mid' y' n' d' o')
    (same : rxBytes r.moved = rxBytes r'.moved) :
    mid = mid' ∧ y = y' ∧ n = n' ∧ d = d' := by
  obtain ⟨_,a,b⟩ := h.events k same
  exact ServicePilotChargedReplay.agree a b rfl

theorem Result.unique (h : Result ram x p b f plans s bs r mid y n d o)
    (k : Result ram x p b f plans s bs r' mid' y' n' d' o') :
    r = r' ∧ mid = mid' ∧ y = y' ∧ n = n' ∧ d = d' ∧
    ServicePilotLiveDecode.bytes o.out = ServicePilotLiveDecode.bytes o'.out ∧
    (o.reads,o.status) = (o'.reads,o'.status) ∧ ∀ q, q < 16 → o.out.r q = o'.out.r q := by
  obtain rfl := h.wire_unique k
  obtain ⟨_,a,b⟩ := h.events k rfl
  obtain ⟨m,y,n,d⟩ := ServicePilotChargedReplay.agree a b rfl
  exact ⟨rfl,m,y,n,d,ServicePilotChargedReplay.terminal a b rfl h.terminal k.terminal⟩

#print axioms Result.wire_unique
#print axioms Result.events
#print axioms Result.public_eq
#print axioms Result.replay
#print axioms Result.unique
end FormLang.Architecture.ServicePilotProbeStream
