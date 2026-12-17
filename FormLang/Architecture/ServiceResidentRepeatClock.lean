import FormLang.Architecture.ServiceResidentRefill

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
/-- No new device operation between CALL and either the next service
boundary or the common serial-failure return. Retain absolute indices. -/
structure Channels where
  reads : Nat
  rx : Nat
  sent : List UInt8

def channels (v : S) : Channels := ⟨v.reads,v.rx,v.sent⟩

inductive Phase where
  | prior (p : Refill.Phase)
  | scan (io : Channels) (p : Advance.State)
  | issue (io : Channels) (s : Gate.S)
  | failed (p : Refusal.State)

/-- Use only the returned CPU, including its live stack and R13. The
scheduler projection primes the translation context as in Submit.enter. -/
def enter (v : S) : Phase :=
  .scan (channels v) (.native 0 (Submit.translated (machine v) (machine v)))

def latch (p : Refill.Phase) : Phase := match p with
  | .read (.active v) => if v.pc = 0x11ec40 then enter v else .prior p
  | _ => .prior p

def route (io : Channels) (p : Advance.State) : Phase := match p with
  | .gate s => if s.pc = 0x11e5ad then .issue io s else .scan io p
  | _ => .scan io p

def branch (io : Channels) (s : Gate.S) : Phase :=
  if s.pc = 0x11e77c then .failed (.fault io.reads io.rx io.sent s) else .issue io s

/-- All boundary changes are tags on the result of an existing tick. -/
def tick (origin : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply) : Phase → Option Phase
  | .prior p => (Refill.tick origin ie u w irq p).map latch
  | .scan io p => (Advance.step p).map (route io)
  | .issue io s => (Issue.advance s).map (branch io)
  | .failed p => (Refusal.step origin ie u w irq p).map Phase.failed

def drive (origin : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply) : Nat → Phase → Option Phase
  | 0,p => some p
  | n+1,p => do drive origin ie u w irq n (← tick origin ie u w irq p)

def Final : Phase → Prop
  | .prior p => Refill.Final p ∧ latch p = .prior p
  | .scan io p => Advance.Terminal p ∧ route io p = .scan io p
  | .issue _ s => Issue.exit s.pc
  | .failed p => Refusal.Terminal p

theorem drive_add (origin : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply)
    (m n : Nat) (p : Phase) : drive origin ie u w irq (m+n) p =
      (drive origin ie u w irq m p).bind (drive origin ie u w irq n) := by
  induction m generalizing p with
  | zero => rw [Nat.zero_add,drive]; rfl
  | succ m ih =>
    rw [Nat.succ_add, drive, drive]
    cases tick origin ie u w irq p with
    | none => rfl
    | some t => exact ih t

theorem link {origin ie u w irq m n p q r}
    (a : drive origin ie u w irq m p = some q) (b : drive origin ie u w irq n q = some r) :
    drive origin ie u w irq (m+n) p = some r := by
  rw [drive_add,a]; exact b

#print axioms enter
#print axioms tick
#print axioms drive
#print axioms Final
#print axioms drive_add
#print axioms link

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
