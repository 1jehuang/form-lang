import FormLang.Architecture.ServiceResidentStage
import FormLang.Architecture.ServiceResidentPacketDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
/-! Actual RAM at the successful issue edge, using the same 64-bit fragment
and flag projection as the linked stage. No fresh payload, return address,
permission checks or memory are injected by the runner. The path certificate
is separate so incorrect encodings cannot be rescued by a proof witness. -/

def fetch (m : Prime.Mem) (pc : Nat) : Option (Op × Nat) :=
  if 0x11e6cb ≤ pc then
    ServiceResidentStage.decodeWindow pc
      (ServiceLoader.block (Prime.image m) pc (min 8 (0x11e713 - pc)))
  else none

def step (s : S) : Option S := do
  let (op, fall) ← fetch s.cpu.m.mem s.pc
  return ⟨op.rip s.cpu fall, op.exec s.cpu fall⟩

def entry (x : XSt) : S := ⟨0x11e6cb, x⟩

def run : Nat → S → Option S
  | 0, s => some s
  | k+1, s => (step s).bind (run k)

/-- Only the input octet and declared payload of the selected packed slot. -/
def Read (i : Nat) (q : Request) (a : Nat) : Prop :=
  a = data i + 9 ∨ ∃ k < q.code.length, a = data i + 12 + k

/-- Qword cells, including the cell containing the single-byte spill. -/
def Write (q : Request) (a : Nat) : Prop :=
  a = 0x11af88 ∨ a = 0x11afa8 ∨ a = 0x11afb0 ∨ a = 0x11afb8 ∨
    ∃ k < q.code.length, k < 256 ∧ a = 0x11b900 + 8*k

def Permit (i : Nat) (q : Request) (x : XSt) : Op → Prop
  | .movzx _ a => Read i q (a.eval x)
  | .store64 a _ => Write q (a.eval x) ∧ a.eval x ≠ 0x11af88 ∧ a.eval x ≠ 0x11afb0
  | .store8 a _ => a.eval x = 0x11afb7
  | .call target => x.r RSP = 0x11af90 ∧ target = 0x10040f
  | _ => True

/-- Linked trace enriched with the operand obligations needed to replay
from live RAM. The entry stack is the one established by the resident loop. -/
inductive Path (i : Nat) (q : Request) : Nat → XSt → Nat → XSt → Nat → Prop where
  | done {p x} : Path i q p x p x 0
  | step {p x op fall p' endPC y n} :
      ServiceResidentStage.fetch p = some (op,fall) → op.rip x fall = p' →
      Permit i q x op → Path i q p' (op.exec x fall) endPC y n →
      Path i q p x endPC y (n+1)

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
