import FormLang.Architecture.ServiceResidentRefillSafe
import FormLang.Architecture.ServiceResidentRefillObserved

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {ph : Phase} {ie : Bool}
variable {left : Nat} {view : Refusal.View} {q : S} {p : Notify.Phase} {res : Done.State}

/-- Drop only the clock tag; the snapshot and its scrub convention are
identical on both sides of admission. -/
def phase : Phase → Notify.Phase
  | .prior p => p
  | .read q => Notify.post q

/-- No future input assumptions. A submission may refill old slots and
set readiness flags, but may not touch the clean execution stage or the
bank. A scrub snapshot is frozen; `wipe` gives the live store progress. -/
structure Cut (_r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (ie : Bool) (u w : Status) (irq : Mask.Supply)
    (i left : Nat) (ph : Phase) (view : Refusal.View) : Prop where
  seen : Notify.snapshot (phase ph) = some view
  status : a.first ≤ view.reads
  rx : Echo.cursor a ≤ view.rx ∧ view.rx ≤ Echo.cursor a+4339
  sent : ∃ m, m ≤ 59 ∧ view.sent = a.out ++
    (e.bytes h.nonce ++ Notify.payload e.number ++ Sys.KResident.done e.number).take m
  clean : Controller.CleanStage view.base
  held : Admission.Holds bank view.base
  exterior : ∀ p, Submit.Away p → ¬ Echo.Scratch p → ¬ Scheduler.Private p → ¬ Scheduler.GP p →
    view.base.m.mem p = pub.m.mem p
  wipe : Renew.cleanup left (phase ph)
  replay : ∀ (u' w' : Status) (g : Mask.Supply),
    (∀ p, a.first ≤ p → p < view.reads → u' p = u p) →
    (∀ p, Echo.cursor a ≤ p → p < view.rx → w' p = w p) →
    (∀ p, a.first+63 ≤ p → p < view.reads → g p = irq p) →
    drive origin ie u' w' g i (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some ph

theorem Cut.reached (p : Cut (h := h) r ie u w irq m left ph view) :
    drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some ph :=
  p.replay u w irq (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem Slice.reached (cut : Slice origin ie u w s j left res q) (irq : Mask.Supply) :
    Relay.cpu origin ie u w irq j (.active s) = some res :=
  cut.replay u w irq (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem lifted {old : Notify.Phase} (p : Renew.Cut r ie u w irq m left old view) :
    Cut (h := h) r ie u w irq m left (latch old) view := by
  have eq (a : Notify.Phase) : phase (latch a) = a := by
    rcases latch_cases a with h | ⟨s,rfl,pc⟩
    · rw [h]; rfl
    · rw [hand pc]; rfl
  refine ⟨by rw [eq]; exact p.seen,p.status,⟨p.rx.1, Nat.le_trans p.rx.2 (by omega)⟩,
    p.sent,p.clean.stage,p.held,fun a _ => p.exterior a,by rw [eq]; exact p.wipe,?_⟩
  exact fun a b g u w h => prior (p.replay a b g u w h)

#print axioms phase
#print axioms Cut.reached
#print axioms Slice.reached
#print axioms lifted

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
