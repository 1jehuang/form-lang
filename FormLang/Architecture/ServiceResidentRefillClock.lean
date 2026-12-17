import FormLang.Architecture.ServiceResidentRenewClock
import FormLang.Architecture.ServiceResidentRelayDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
/-- Start on the live publication clock. At the nonempty permission
branch only, continue with the *same* packet/return/scrub evaluator as
at boot. The branch itself consumes the last reader step; this tag costs
nothing and does not change RAM, registers, device cursors or output. -/
inductive Phase where
  | prior (p : Notify.Phase)
  | read (p : Done.State)

def latch (p : Notify.Phase) : Phase :=
  match p with
  | .shared (.wire (.post (.active s))) =>
    if s.pc = 0x11e4c0 then .read (.active s) else .prior p
  | _ => .prior p

def tick (x : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply) : Phase → Option Phase
  | .prior p => (Renew.tick x ie u w irq p).map latch
  | .read t => (Relay.step x ie u w irq t).map Phase.read

def drive (x : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply) : Nat → Phase → Option Phase
  | 0,p => some p
  | n+1,p => do drive x ie u w irq n (← tick x ie u w irq p)

def Final : Phase → Prop
  | .prior p => Notify.Final p ∧ latch p = .prior p
  | .read t => Relay.Terminal t

theorem drive_add (x : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply)
    (n k : Nat) (p : Phase) : drive x ie u w irq (n+k) p =
      (drive x ie u w irq n p).bind (drive x ie u w irq k) := by
  induction n generalizing p with
  | zero => rw [Nat.zero_add,drive]; rfl
  | succ n ih =>
    rw [Nat.succ_add,drive,drive]
    cases tick x ie u w irq p with
    | none => rfl
    | some r => exact ih r

theorem append {x ie u w irq n k p r t} (left : drive x ie u w irq n p = some r)
    (right : drive x ie u w irq k r = some t) : drive x ie u w irq (n+k) p = some t := by
  rw [drive_add,left]; exact right

theorem read_eq (x : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply)
    (n : Nat) (s : Done.State) : drive x ie u w irq n (.read s) =
      (Relay.cpu x ie u w irq n s).map Phase.read := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [drive,tick,Relay.cpu]
    cases Relay.step x ie u w irq s with
    | none => rfl
    | some v => exact ih v

theorem hand {s : S} (pc : s.pc = 0x11e4c0) :
    latch (Notify.post (.active s)) = .read (.active s) := by
  simp [Notify.post,latch,pc]

#print axioms drive_add
#print axioms append
#print axioms read_eq
#print axioms hand

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
