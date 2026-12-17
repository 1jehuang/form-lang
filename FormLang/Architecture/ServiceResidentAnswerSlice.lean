import FormLang.Architecture.ServiceResidentAnswerRun
import FormLang.Architecture.ServiceResidentAnswerClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
/-- The memory obtained by clearing exactly the initial segment of one
record, including any bytes that share a word with other owners. -/
def partialRAM (b : XSt) (i a : Nat) :=
  (write b (base i) (List.replicate (count a) 0)).m.mem

/-- The clock is local to the common erasure code, before the separate
sequence increment. It is used only in proofs, never by the machine. -/
structure Move (i a : Nat) (x y : XSt) : Prop where
  tag : y.r 6 = x.r 6
  value : y.r 8 = x.r 8
  mem : ∀ b, x.m.mem = partialRAM b i a → y.m.mem = partialRAM b i (a+1)

inductive Slice (i : Nat) : Nat → Nat → S → S → Prop where
  | nil {a s} : Slice i a 0 s s
  | cons {a n s t u} : Trail i 1 s t → Move i a s.cpu t.cpu →
      Slice i (a+1) n t u → Slice i a (n+1) s u

structure Cursor (x : XSt) (i j : Nat) : Prop where
  text : Text x.m.mem
  ax : x.r 0 = base i + 1 + 2*j
  dx : x.r 2 = base i + 271

def loopPC (j : Nat) := if j = 135 then 0x11e840 else 0x11e830

variable {a i : Nat} {x y : XSt}

theorem idle (mem : y.m.mem = x.m.mem) (tag : y.r 6 = x.r 6) (value : y.r 8 = x.r 8)
    (h : count (a+1) = count a) : Move i a x y := by
  refine ⟨tag,value,fun b eq => ?_⟩
  rw [mem,eq,partialRAM,partialRAM,h]

theorem erase (p : Nat) (mem : y.m.mem = (zeroAt x p).m.mem)
    (tag : y.r 6 = x.r 6) (value : y.r 8 = x.r 8)
    (addr : p = base i + count a) (h : count (a+1) = count a + 1) : Move i a x y := by
  refine ⟨tag,value,fun b eq => ?_⟩
  rw [mem,partialRAM,h,List.replicate_succ',ServiceResidentPacked.write_append,
    List.length_replicate,addr]
  simp only [write, zeroAt, store, setM_mem]
  change X86.upd x.m.mem _ (Isa.putB (x.m.mem _) _ 1 0) = _
  rw [eq]
  rfl

theorem single {s t : S} (a : Nat) (h : Trail i 1 s t) (m : Move i a s.cpu t.cpu) :
    Slice i a 1 s t := .cons h m .nil

#print axioms idle
#print axioms erase
#print axioms single

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
