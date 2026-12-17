import FormLang.Architecture.ServiceResidentRenewCycle

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

/-- In a scrub view, the base is the frozen input, NOT the live RAM.
The ordered stores of the wipe determine the latter. A success has an
extra status instruction; never label a shorter refusal as success. -/
def cleanup (left : Nat) : Notify.Phase → Prop
  | .shared (.wire (.post (.scrub v w))) => ∃ (ok : Bool) (j : Nat),
      j + left = Scrub.cost ok ∧ Scrub.Prefix resident (bytes (machine v)) j w ∧
      (j < Scrub.cost ok → w.out = none) ∧ (j ≤ Scrub.cost ok - 10267 → w.probes = []) ∧
      (Scrub.cost ok - 10267 ≤ j → w.stores = (writes resident).reverse)
  | _ => True

/-- An observed suffix relative to the mask-entry cut. Preserve the
current count, both absolute device indices and the actual stack frame. -/
structure Slice (origin : XSt) (count : Nat) (ie : Bool) (u w : Status) (irq : Mask.Supply)
    (s : S) (i left : Nat) (ph : Notify.Phase) (q : S) : Prop where
  seen : Notify.snapshot ph = some ⟨q.reads,q.rx,q.sent,machine q⟩
  status : s.reads ≤ q.reads
  rx : s.rx ≤ q.rx ∧ q.rx ≤ s.rx+2
  sent : ∃ m, m ≤ 12 ∧ q.sent = s.sent ++ (Sys.KResident.done count).take m
  memory : Mask.Keeps s.base q.base
  wipe : cleanup left ph
  replay : ∀ (u' w' : Status) (g : Mask.Supply),
    (∀ p, s.reads ≤ p → p < q.reads → u' p = u p) →
    (∀ p, s.rx ≤ p → p < q.rx → w' p = w p) →
    (∀ p, s.reads-1 ≤ p → p < q.reads → g p = irq p) →
    drive origin ie u' w' g i (Notify.post (Done.hand ie s)) = some ph

open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}

/-- One projection, including interrupted reads and early wire failures.
Only low-mask idle can require an unbounded number of status reads. -/
structure Cut (_r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) (ie : Bool) (u w : Status) (irq : Mask.Supply)
    (i left : Nat) (ph : Notify.Phase) (view : Refusal.View) : Prop where
  seen : Notify.snapshot ph = some view
  status : a.first ≤ view.reads
  rx : Echo.cursor a ≤ view.rx ∧ view.rx ≤ Echo.cursor a+19
  sent : ∃ m, m ≤ 59 ∧ view.sent = a.out ++
    (e.bytes nonce ++ Notify.payload e.number ++ Sys.KResident.done e.number).take m
  clean : Controller.Sanitized ram e fs view.base
  held : Admission.Holds bank view.base
  exterior : Advance.keeps v view.base
  wipe : cleanup left ph
  replay : ∀ (u' w' : Status) (g : Mask.Supply),
    (∀ p, a.first ≤ p → p < view.reads → u' p = u p) →
    (∀ p, Echo.cursor a ≤ p → p < view.rx → w' p = w p) →
    (∀ p, a.first+63 ≤ p → p < view.reads → g p = irq p) →
    drive origin ie u' w' g i (Notify.beginAt v a.first (Echo.cursor a) a.out) = some ph

variable {ie : Bool} {i left : Nat} {ph : Notify.Phase} {view : Refusal.View} {q : S}

theorem Cut.reached (p : Cut r ie u w irq i left ph view) : drive origin ie u w irq i (Notify.beginAt v a.first (Echo.cursor a) a.out) = some ph :=
  p.replay u w irq (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem Slice.reached (p : Slice origin e.number ie u w irq s i left ph q) : drive origin ie u w irq i (Notify.post (Done.hand ie s)) = some ph :=
  p.replay u w irq (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

#print axioms Cut.reached
#print axioms Slice.reached

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
