import FormLang.Architecture.ServiceResidentRing
import FormLang.Architecture.ServiceResidentSubmitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
/-- Live 64-bit projection of the first form_ready caller. Keep the actual
registers, CF/ZF, memory and data-access cache effects. Code reads use the
same physical byte view as Submit. Only the two linked successors are exits. -/
structure Text (m : Prime.Mem) : Prop where
  body : ServiceLoader.block (Prime.image m) 0x11e550 93 = Scheduler.guardBytes.data.toList

inductive Op where
  | found | jne (delta : Nat) | cursor | offset | range | ja (delta : Nat)
  | copy | align | divide | mask | bit | jae (delta : Nat) | index | flag | clear
  deriving DecidableEq, Repr

structure S where
  pc : Nat
  cpu : XSt

def entry (x : XSt) : S := ⟨0x11e550,x⟩

def exit (pc : Nat) := pc = 0x11e77c ∨ pc = 0x11e5ad

def row (x : XSt) := (view x).mem CUR

def flag (x : XSt) := addr (row x + 64)

/-- Only the words whose values are compared need be representable.
In particular we need no bound on initial register or memory contents elsewhere. -/
structure Fits (x : XSt) : Prop where
  rax : x.r 0 < 2^64
  cursor : row x < 2^64
  ready : row x ≥ 64 → row x < 128 → row x % 4 = 0 → x.m.mem (flag x) < 2^64

/-- The three accesses in the success path, with the write reusing the
flag comparison address. No requirement on the rest of the address space. -/
structure Mapped (x : XSt) : Prop where
  current : Hit x.m (addr CUR) false
  ready : ∀ a, 64 ≤ a → a < 128 → ∀ w, Hit x.m (addr (a + 64)) w

#print axioms Text
#print axioms Fits
#print axioms Mapped

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
