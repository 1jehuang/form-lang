import FormLang.Architecture.ServiceResidentRepeat

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
/-- Executable resident fragments. A paid call stops at the actual guest
entry. Resumption after the guest is a separate, certified event, not an
instruction or an oracle in the controller. The I/O cursors are absolute. -/
inductive Phase where
  | prior (p : Repeat.Phase)
  | stage (io : Repeat.Channels) (p : Gate.S)
  | reset (io : Repeat.Channels) (old : Prime.Mem) (p : Gate.S)
  | answer (io : Repeat.Channels) (p : Gate.S)

def latch (p : Repeat.Phase) : Phase := match p with
  | .issue io s =>
      if s.pc = 0x11e6cb then .stage io s
      else if s.pc = 0x11e80a then .answer io s else .prior p
  | _ => .prior p

/-- Restore exactly the caller view carried from callee entry. The
wrapper scan itself still operates on the active return memory. -/
def finish (io : Repeat.Channels) (old : Prime.Mem) (p : Gate.S) : Phase :=
  if p.pc = 0x11ea01 then .answer io ⟨p.pc,ServicePilotRestoreRaw.raw p.cpu old⟩
  else .reset io old p

def returned (io : Repeat.Channels) (callee out : XSt) : Phase :=
  .reset io callee.m.mem ⟨0x11e713,ServiceResidentReset.prime out⟩

def tick (origin : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply) : Phase → Option Phase
  | .prior p => (Repeat.tick origin ie u w irq p).map latch
  | .stage io p => (Transfer.advance p).map (Phase.stage io)
  | .reset io old p => (Reclaim.advance p).map (finish io old)
  | .answer io p => (Answer.step p).map (Phase.answer io)

def drive (origin : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply) : Nat → Phase → Option Phase
  | 0,p => some p
  | n+1,p => do drive origin ie u w irq n (← tick origin ie u w irq p)

def Final : Phase → Prop
  | .prior p => Repeat.Final p ∧ latch p = .prior p
  | .stage _ p => Transfer.exit p.pc
  | .reset _ _ p => Reclaim.stop p.pc
  | .answer _ p => Answer.exit p.pc

theorem drive_add (origin : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply)
    (m n : Nat) (p : Phase) : drive origin ie u w irq (m+n) p =
      (drive origin ie u w irq m p).bind (drive origin ie u w irq n) := by
  induction m generalizing p with
  | zero => rw [Nat.zero_add,drive]; rfl
  | succ m ih =>
    rw [Nat.succ_add,drive,drive]
    cases tick origin ie u w irq p with
    | none => rfl
    | some t => exact ih t

theorem link {origin ie u w irq m n p q r}
    (a : drive origin ie u w irq m p = some q) (b : drive origin ie u w irq n q = some r) :
    drive origin ie u w irq (m+n) p = some r := by
  rw [drive_add,a]; exact b

#print axioms drive_add
#print axioms link

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
