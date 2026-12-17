import FormLang.Architecture.ServiceResidentNotifyRow
import FormLang.Architecture.ServiceResidentNotifyPrefix

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
/-- In a scrub view the processor is the frozen input to the wipe. The
ordered stores and scans, not this CPU, describe the evolving scrub RAM. -/
def cleanup (left : Nat) : Phase → Prop
  | .shared a => Advance.cleanup left a
  | .send _ => True

/-- A standalone suffix beginning on the returned selector CPU. -/
structure Slice (origin y : XSt) (count : Nat) (ie : Bool) (st : Status) (i r : Nat)
    (out : List UInt8) (k left : Nat) (ph : Phase) (s : Refusal.View) : Prop where
  seen : snapshot ph = some s
  status : i ≤ s.reads ∧ s.reads ≤ i+12000000
  rx : s.rx = r
  sent : ∃ m, m ≤ 12 ∧ s.sent = out ++ (payload count).take m
  memory : s.base.m.mem = y.m.mem
  wipe : cleanup left ph
  replay : ∀ (u w : Status) (irq : Mask.Supply),
    (∀ q, i ≤ q → q < s.reads → u q = st q) →
    drive origin ie u w irq k (.send (entry y i r out)) = some ph

open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}

/-- No owner lookup or unique-value assumption: both prefixes and their
wire bytes belong to this occurrence in the original schedule. -/
structure Cut (_r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z) (ie : Bool) (u w : Status)
    (i left : Nat) (ph : Phase) (s : Refusal.View) : Prop where
  seen : snapshot ph = some s
  status : a.first ≤ s.reads ∧ s.reads ≤ a.first+64000000
  rx : Echo.cursor a ≤ s.rx ∧ s.rx ≤ Echo.cursor a+17
  sent : ∃ m, m ≤ 47 ∧ s.sent = a.out ++ (e.bytes nonce ++ payload e.number).take m
  clean : Controller.Sanitized ram e fs s.base
  held : Admission.Holds bank s.base
  exterior : Advance.keeps v s.base
  wipe : cleanup left ph
  replay : ∀ (u' w' : Status) (irq : Mask.Supply),
    (∀ q, a.first ≤ q → q < s.reads → u' q = u q) →
    (∀ q, Echo.cursor a ≤ q → q < s.rx → w' q = w q) →
    drive origin ie u' w' irq i (beginAt v a.first (Echo.cursor a) a.out) = some ph

theorem Cut.reached {r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z} {ie i left ph s}
    (p : Cut r ie u w i left ph s) (irq : Mask.Supply) :
    drive origin ie u w irq i (beginAt v a.first (Echo.cursor a) a.out) = some ph :=
  p.replay u w irq (fun _ _ _ => rfl) (fun _ _ _ => rfl)

#print axioms Slice
#print axioms Cut
#print axioms Cut.reached

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
