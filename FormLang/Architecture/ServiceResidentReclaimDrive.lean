import FormLang.Architecture.ServiceResidentReclaimRun
import FormLang.Architecture.ServicePlatformInitDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
/-- Decode at the current byte PC. Fallthrough and both signed branches
use the displacement in the live instruction, not a PC-indexed lookup.
RET reads the actual translated stack slot. -/
def bodyFetch (s : S) : Option (XInstr × Nat) :=
  dec (bytesOf (ServiceLoader.block (Prime.image s.cpu.m.mem) s.pc 12))

def target (s : S) (i : XInstr) (k : Nat) : Option Nat :=
  match i with
  | .ret => Guest.RetAccess.destination s.cpu
  | _ => (Guest.Fetch.byteNext ((s.pc : Int) + k) s.cpu i).map Int.toNat

def bodyStep (s : S) : Option S := do
  let (i,k) ← bodyFetch s
  let pc ← target s i k
  some ⟨pc,exec1 i s.cpu⟩

/-- Only the two reviewed instruction ranges. No transition tick at a
range change. Full decoding here does not assert external fetch effects. -/
def advance (s : S) : Option S :=
  if 0x1006c0 ≤ s.pc ∧ s.pc < 0x100724 then bodyStep s
  else if 0x11e713 ≤ s.pc ∧ s.pc < 0x11e784 then step s
  else none

def drive : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do drive n (← advance s)

def stop (pc : Nat) := pc = 0x11ea01 ∨ pc = 0x11e450

#print axioms advance
#print axioms drive

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
