import FormLang.Architecture.ServiceResidentNotifyRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
/-- The old clock already executes wire failures, RET and mapped scrub.
Latch only its drained selector into the NEXT writer. The latch costs no
instruction and does not seek either tape. -/
inductive Phase where
  | shared (a : Advance.Phase)
  | send (s : S)

def arrive (a : Advance.Phase) : Phase := match a with
  | .scan z (.caller s) =>
    if s.pc = 0x11eb26 then .send (entry s.cpu z.reads z.rx z.sent) else .shared a
  | _ => .shared a

def post (w : Done.State) : Phase := .shared (.wire (.post w))

def target (ie : Bool) (s : S) : Phase :=
  if s.pc = 0x11e450 then post (Done.hand ie s) else .send s

def beginAt (v : XSt) (i r : Nat) (out : List UInt8) := Phase.shared (Advance.beginAt v i r out)

def tick (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply) : Phase → Option Phase
  | .shared a => (Advance.tick origin ie st d irq a).map arrive
  | .send s => (step st s).map (target ie)

def drive (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply) :
    Nat → Phase → Option Phase
  | 0,s => some s
  | n+1,s => do drive origin ie st d irq n (← tick origin ie st d irq s)

def Final : Phase → Prop
  | .shared a => Advance.Final a
  | .send s => s.pc = 0x11e428

def snapshot : Phase → Option Refusal.View
  | .shared a => Advance.snapshot a
  | .send s => some ⟨s.reads,s.rx,s.sent,machine s⟩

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

#print axioms arrive
#print axioms tick
#print axioms drive
#print axioms snapshot
#print axioms drive_add
#print axioms append

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
