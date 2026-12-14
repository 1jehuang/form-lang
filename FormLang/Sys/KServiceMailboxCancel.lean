import FormLang.Sys.KServiceSlotPublish
import FormLang.Sys.KServiceMailboxBounds

/-!
# Cancelling an in-flight mailbox commit

`KServiceMailbox` assumes an atomic commit of the retained words and the
selected slot. Here the commit of one successful poll is split into
`steps = 271 + 2 + 1` micro-steps: the 271 slot-image bytes (old image
overwritten byte by byte), the two serial reply bytes, then one final
linearization step that publishes the retained words and the slot state.
A timer interrupt may abort after any number `k ≤ steps` of micro-steps.

Model premise (not derived from pilot code): the logical device is the
pre-commit device until the final linearization step, and the physical
staged bytes are discarded by abort. Under that premise we prove that abort
plus retry yields exactly the completed state, that no partial reply is
readable or acknowledgeable, and that budgets are charged exactly once.

Whether the pilot masks IF during commit is NOT established: the only
RFLAGS fact found is the SYSCALL `fmask := 0x200` in `X86Trap`, which is not
tied to the poll path, so the masked-interrupt alternative is not claimed.
-/
namespace FormLang.Sys.KServiceMailboxCancel
open KServiceMailbox KServiceSlotLayout KServiceABI KServiceArbiter

/-- Number of micro-steps in one commit. -/
def steps : Nat := 271 + 2 + 1

/-- An in-flight commit of the poll `advance base.words (inbox base) = some (i,p,t)`,
interrupted after `k` micro-steps. -/
structure Inflight where
  base : Device
  i : Bool
  p : Reply
  t : Words
  ok : advance base.words (inbox base) = some (i,p,t)
  k : Nat
  le : k ≤ steps

/-- Physical slot bytes after `k` micro-steps (a partial overwrite). -/
def image (f : Inflight) : List UInt8 :=
  (encode (.ready f.p)).take f.k ++ (encode (slot f.base f.i)).drop f.k

/-- Serial reply bytes emitted so far. -/
def sent (f : Inflight) : List UInt8 := [f.p.1, f.p.2].take (f.k - 271)

def committed (f : Inflight) : Prop := f.k = steps
instance (f : Inflight) : Decidable (committed f) := inferInstanceAs (Decidable (_ = _))

/-- Logical device state observed after an abort at `f`. -/
def abort (f : Inflight) : Device := if committed f then service f.base else f.base

/-- Retry re-runs the poll only if the aborted commit did not linearize. -/
def retry (f : Inflight) : Device := if committed f then abort f else service (abort f)

/-- Abort yields either the pre-commit or the completed state. -/
theorem abort_cases (f : Inflight) : abort f = f.base ∨ abort f = service f.base := by
  unfold abort; split <;> simp

/-- Abort plus retry always equals the completed atomic commit. -/
theorem abort_retry (f : Inflight) : retry f = service f.base := by
  unfold retry abort; split <;> simp_all

/-- The interrupted channel's slot was pending, so before linearization there
is no readable reply on it. -/
theorem partial_unreadable (f : Inflight) (h : ¬ committed f) : read (abort f) f.i = none := by
  obtain ⟨x,src,_⟩ := source f.ok
  simp [abort,h,KServiceMailbox.read,src]

/-- No partial reply is ever acknowledged, whatever counter is presented,
even if some slot bytes or serial bytes have already been emitted. -/
theorem partial_no_ack (f : Inflight) (h : ¬ committed f) (m : UInt64) :
    ack (abort f) f.i m = none ∧ act (abort f) (.release f.i m) = abort f := by
  have r := partial_unreadable f h
  have a : ack (abort f) f.i m = none := by simp [ack,r]
  exact ⟨a, by simp [act,a]⟩

/-- Any acknowledged reply after abort is the full, completed image. -/
theorem ack_only_complete (f : Inflight) {m u} (h : ack (abort f) f.i m = some u) :
    committed f ∧ read (abort f) f.i = some (ticket (service f.base) f.i, f.p) ∧
      encode (slot (abort f) f.i) = [3,2,0,f.p.1,f.p.2] ++ List.replicate 266 0 := by
  by_cases c : committed f
  · have r : read (abort f) f.i = some (ticket (service f.base) f.i, f.p) := by
      simp only [abort,c,↓reduceIte]; exact published f.ok
    exact ⟨c, r, (KServiceSlotPublish.read_image.mp r).2⟩
  · simp [(partial_no_ack f c m).1] at h

/-- Budgets: abort followed by retry debits exactly one slot ticket on the
interrupted channel and none on the other, never twice. -/
theorem charged_once (f : Inflight) (j : Bool) :
    (ticket (retry f) j).toNat + (if j = f.i then 1 else 0) = (ticket f.base j).toNat := by
  rw [abort_retry]; exact debit f.ok j

/-- Before linearization an abort charges nothing. -/
theorem abort_uncharged (f : Inflight) (h : ¬ committed f) : (abort f).words = f.base.words := by
  simp [abort,h]

/-- The physical bytes at an interrupt really are partial: the image is a
prefix of the new image glued to a suffix of the old one, with 271 bytes. -/
theorem image_length (f : Inflight) : (image f).length = 271 := by
  have := f.le
  simp [image,steps] at *; omega

/-- After retry, the completed reply remains readable under every later
history without its release, so a retried read sees the same full reply. -/
theorem retry_retained (f : Inflight) (es : List Event)
    (keep : Event.release f.i (ticket (service f.base) f.i) ∉ es) :
    read (es.foldl act (retry f)) f.i = some (ticket (service f.base) f.i, f.p) := by
  rw [abort_retry]; exact retained (published f.ok) es keep

end FormLang.Sys.KServiceMailboxCancel
