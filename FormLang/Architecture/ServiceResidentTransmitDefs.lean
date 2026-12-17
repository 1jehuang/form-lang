import FormLang.Architecture.ServiceResidentTransmitPorts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- The seven sends, in order. ECX counts down except in the epoch
loop, where RCX must keep the scaled account index for the fuel LEAs. -/
inductive Field where
  | nonce | number | owner | tag | value | epoch | fuel
  deriving DecidableEq, Repr

def fields : List Field := [.nonce,.number,.owner,.tag,.value,.epoch,.fuel]

def Field.size : Field → Nat
  | .owner | .tag | .value => 1
  | _ => 8

def Field.extra : Field → Nat
  | .owner | .tag | .value => 3
  | _ => 6

def Field.start : Field → Nat
  | .nonce => 0x11e848
  | .number => 0x11e886
  | .owner => 0x11e8c6
  | .tag => 0x11e8ef
  | .value => 0x11e91f
  | .epoch => 0x11e950
  | .fuel => 0x11e9d0

def Field.beginPC : Field → Nat
  | .nonce => 0x11e84d
  | .number => 0x11e88b
  | .owner => 0x11e8c6
  | .tag => 0x11e8ef
  | .value => 0x11e91f
  | .epoch => 0x11e965
  | .fuel => 0x11e9de

def Field.poll : Field → Nat
  | .nonce => 0x11e865
  | .number => 0x11e8a5
  | .owner => 0x11e8dd
  | .tag => 0x11e90d
  | .value => 0x11e93d
  | .epoch => 0x11e97d
  | .fuel => 0x11e9f5

def Field.emit : Field → Nat
  | .nonce => 0x11e871
  | .number => 0x11e8b1
  | .owner => 0x11e8e9
  | .tag => 0x11e919
  | .value => 0x11e949
  | .epoch => 0x11e9bf
  | .fuel => 0x11ea20

def Field.next : Field → Nat
  | .nonce => 0x11e886
  | .number => 0x11e8c6
  | .owner => 0x11e8ef
  | .tag => 0x11e91f
  | .value => 0x11e950
  | .epoch => 0x11e9d0
  | .fuel => 0x11ea31

def Field.setup : Field → Nat
  | .nonce => 1
  | .number => 1
  | .owner => 0
  | .tag => 0
  | .value => 0
  | .epoch => 4
  | .fuel => 2

def Field.afterByte (w : Field) (k : Nat) := if k+1 = w.size then w.next else w.beginPC

def Field.addr (w : Field) (v : XSt) := match w with
  | .nonce => 0x11b408
  | .number => 0x11b400
  | .epoch => 0x11b800 + 16*v.r 5
  | .fuel => 0x11b808 + 16*v.r 5
  | _ => 0

def Field.bytes (w : Field) (v : XSt) : List UInt8 := match w with
  | .owner => [(v.r 5).toUInt8]
  | .tag => [(v.r 6).toUInt8]
  | .value => [(v.r 8).toUInt8]
  | _ => Sys.KResident.putLE 8 (v.m.mem (w.addr v))

def bytes (v : XSt) (ws : List Field) := ws.flatMap (fun w => w.bytes v)

/-- Readable data: only the ticket and the selected account. -/
def Allowed (v : XSt) (a : Nat) : Prop :=
  (0x11b400 ≤ a ∧ a < 0x11b410) ∨
    (v.r 5 < 16 ∧ 0x11b800+16*v.r 5 ≤ a ∧ a < 0x11b810+16*v.r 5)

inductive Op where
  | nonce | number | limit | limitDI | nop | testTx | dec | decDI | status | input | testError
  | bumpDI | bumpSI | data | loadDI | loadSI | output | endNonce | endNumber
  | owner | tag | value | index | shift | epoch | endEpoch | fuel | endFuel | compare8 | compareDI
  | jmp (back : Bool) (delta : Nat)
  | je (back : Bool) (delta : Nat)
  | jne (back : Bool) (delta : Nat)
  deriving DecidableEq, Repr

def exit (pc : Nat) := pc = 0x11e77c ∨ pc = 0x11ea31
instance (p : Nat) : Decidable (exit p) := by unfold exit; infer_instance

def Site (pc : Nat) := (0x11e848 ≤ pc ∧ pc < 0x11e989) ∨
  (0x11e9bf ≤ pc ∧ pc < 0x11ea01) ∨ (0x11ea20 ≤ pc ∧ pc < 0x11ea31)
instance (p : Nat) : Decidable (Site p) := by unfold Site; infer_instance

#print axioms Field.bytes
#print axioms Allowed

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
