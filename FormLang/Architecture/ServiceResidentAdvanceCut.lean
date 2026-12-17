import FormLang.Architecture.ServiceResidentAdvanceExecute

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z}

/-- During a failed scrub, use Refusal's actual ordered store history.
The view's base there is the frozen input to the wipe, not scrubbed RAM. -/
def cleanup (left : Nat) : Phase → Prop
  | .wire s => Refusal.Wiping left s
  | .scan _ _ => True

def keeps (v y : XSt) := ∀ p, ¬ Echo.Scratch p → ¬ Scheduler.Private p → ¬ Scheduler.GP p →
  y.m.mem p = v.m.mem p

/-- Cursor ranges are absolute. Arbitrary replay inputs need only agree on
consumed samples, not on past traffic or on a future acknowledgment. -/
structure Cut (_r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) (ie : Bool) (u w : Status)
    (i left : Nat) (ph : Phase) (s : Refusal.View) : Prop where
  seen : snapshot ph = some s
  status : a.first ≤ s.reads ∧ s.reads ≤ a.first+52000000
  rx : Echo.cursor a ≤ s.rx ∧ s.rx ≤ Echo.cursor a+17
  sent : ∃ m, m ≤ 35 ∧ s.sent = a.out ++ (e.bytes nonce).take m
  clean : Controller.Sanitized ram e fs s.base
  held : Admission.Holds bank s.base
  exterior : keeps v s.base
  wipe : cleanup left ph
  replay : ∀ (u' w' : Status) (irq : Mask.Supply),
    (∀ q, a.first ≤ q → q < s.reads → u' q = u q) →
    (∀ q, Echo.cursor a ≤ q → q < s.rx → w' q = w q) →
    drive origin ie u' w' irq i (beginAt v a.first (Echo.cursor a) a.out) = some ph

theorem Cut.reached {ie i left ph s} (p : Cut r ie u w i left ph s) (irq : Mask.Supply) :
    drive origin ie u w irq i (beginAt v a.first (Echo.cursor a) a.out) = some ph :=
  p.replay u w irq (fun _ _ _ => rfl) (fun _ _ _ => rfl)

#print axioms Cut
#print axioms Cut.reached

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
