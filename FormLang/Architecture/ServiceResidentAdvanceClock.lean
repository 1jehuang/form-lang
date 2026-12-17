import FormLang.Architecture.ServiceResidentAdvanceFirst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
/-- A single clock from publication. Retain both counters, output and the
source of the transition throughout selection. On refusal the projection
continues through RET and OUT; there is no selector on that edge. -/
inductive Phase where
  | wire (s : Refusal.State)
  | scan (z : Echo.S) (s : State)

def latch (s : Refusal.State) : Phase := match s with
  | .ack z => if z.pc = 0x11e541 ∨ z.pc = 0x11eb05 then .scan z (start z) else .wire s
  | _ => .wire s

def beginAt (v : XSt) (i r : Nat) (out : List UInt8) := Phase.wire (Refusal.start v i r out)

def tick (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply) : Phase → Option Phase
  | .wire s => (Refusal.step origin ie st d irq s).map latch
  | .scan z s => (step s).map (Phase.scan z)

def drive (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply) :
    Nat → Phase → Option Phase
  | 0,s => some s
  | n+1,s => do drive origin ie st d irq n (← tick origin ie st d irq s)

def Final : Phase → Prop
  | .wire s => Refusal.Terminal s
  | .scan _ s => Terminal s

def snapshot : Phase → Option Refusal.View
  | .wire s => Refusal.view s
  | .scan z s => some ⟨z.reads,z.rx,z.sent,s.cpu⟩

theorem drive_add (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply)
    (n k : Nat) (s : Phase) : drive origin ie st d irq (n+k) s =
      (drive origin ie st d irq n s).bind (drive origin ie st d irq k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,drive]; rfl
  | succ n ih =>
    rw [Nat.succ_add,drive,drive]
    cases tick origin ie st d irq s with
    | none => rfl
    | some u => exact ih u

theorem append {origin ie st d irq n k s t u}
    (a : drive origin ie st d irq n s = some t) (b : drive origin ie st d irq k t = some u) :
    drive origin ie st d irq (n+k) s = some u := by rw [drive_add,a]; exact b

#print axioms drive_add
#print axioms append

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
