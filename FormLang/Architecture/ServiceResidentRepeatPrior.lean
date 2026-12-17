import FormLang.Architecture.ServiceResidentRepeatView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Visit} {ph : Phase} {ie : Bool}

open ServiceResidentWipe in
private theorem scrub_ne_active {ph' : Refill.Phase} (left : Nat) (v : S) (a : Scrub.S)
    (bad : Refill.phase ph' = Notify.post (.scrub v a)) :
    Refill.drive origin ie u w irq left ph' ≠ some (.read (.active s)) := by
  induction left generalizing a ph' with
  | zero =>
    rw [Refill.drive]
    intro eq
    cases eq
    simp [Refill.phase, Notify.post] at bad
  | succ n ih =>
    cases ph' with
    | prior p =>
      change p = _ at bad
      subst p
      rw [Refill.drive, Refill.tick, Renew.tick, Notify.post, Notify.tick, Advance.tick,
        Refusal.step, Done.stepAt]
      cases Scrub.step (Scrub.ram (bytes (machine v))) (Scrub.live (bytes (machine v))) a with
      | none => simp
      | some a' => exact ih (ph' := .prior (Notify.post (.scrub v a'))) a' rfl
    | read p =>
      simp [Refill.phase, Notify.post] at bad
      subst p
      rw [Refill.drive, Refill.tick, Relay.step, Done.stepAt]
      all_goals try solve | simp
      cases Scrub.step (Scrub.ram (bytes (machine v))) (Scrub.live (bytes (machine v))) a with
      | none => simp
      | some a' => exact ih (ph' := .read (.scrub v a')) a' rfl

theorem before {q : Refill.Phase} {witness : Refusal.View} {left newLeft : Nat}
    (p : Refill.Cut (h := h) r ie u w irq m left q witness)
    (rest : Refill.drive origin ie u w irq left q = some (.read (.active s))) :
    Refill.Cut (h := h) r ie u w irq m newLeft q witness := by
  refine { p with wipe := ?_ }
  unfold Renew.cleanup
  split
  · exact (scrub_ne_active (ph' := q) left _ _ (by assumption) rest).elim
  · trivial

theorem previous {q : Refill.Phase} {witness : Refusal.View} {left : Nat}
    (p : Refill.Cut (h := h) r ie u w irq m left q witness) (same : latch q = .prior q) :
    Cut (h := h) r ie u w irq m left (.prior q) witness none := by
  refine ⟨p.seen, p.status, p.rx, p.sent, p.clean, fun i hi _ => p.held i hi,
    fun i away scratch priv gp _ => p.exterior i away scratch priv gp, p.wipe, ?_⟩
  intro u' w' g hu hw hg
  simpa only [same] using prior (p.replay u' w' g hu hw hg)

#print axioms before
#print axioms previous

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
