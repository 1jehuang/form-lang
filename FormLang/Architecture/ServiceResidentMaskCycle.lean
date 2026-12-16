import FormLang.Architecture.ServiceResidentMaskFrame
import FormLang.Architecture.ServiceResidentMaskKeep
import FormLang.Architecture.ServiceResidentTraffic

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResidentIdle
open Sys.X86Trap (St KCS KSS)
open Hardware.DeviceBoundary (Irq)

/-- Project only the kernel-mode fields used by the supervisor idle model.
That projection assumes masked interrupts at CALL, kernel segments and
separate gate state. Stack slots refer to the actual aligned machine words. -/
def trap (s : S) : St :=
  ⟨(machine s).r,s.sp/8,s.pc,2,KCS,KSS,0,0,fun j => s.base.m.mem (8*j),0,0,0⟩

/-- Import the live stack (leaving non-aligned keys alone) and the three
volatile registers written by the gates. Other GPRs are framed by Returned.
Only IF is tracked through the trap. ZF is redefined before its next use. -/
def restore (s : S) (y : St) : S :=
  let mem := fun a => if a % 8 = 0 then y.mem (a/8) else s.base.m.mem a
  let base := {s.base with m := {s.base.m with mem := mem}}
  {s with base, sp := 8*y.rsp, pc := y.rip, ax := y.gpr 0, dx := y.gpr 2, di := y.gpr 7}

/-- A single idle excursion. No EOI, no return. Neither a UART-ready
sample nor an interrupt is supplied by this transition. -/
def resume (irq : Irq) (s : S) : Option S := do
  let a := gate (site resident 0) (trap s)
  let i ← interrupt resident irq (halted a)
  let (ports,k) ← handler resident i
  guard (ports == [(0x20,0x20)])
  return restore s (gate (site resident 23) (cli k))

abbrev Supply := Nat → Option Irq

/-- Index an opportunity for an idle interrupt by the just-consumed LSR
sample. An absent interrupt supplies no CPU resumption. -/
def wakeAt (f : Supply) (s : S) := (f (s.reads-1)).bind (fun irq => resume irq s)

def Offered (f : Supply) (i : Nat) := ∃ irq, f i = some irq ∧ irq.enabled ∧ irq.pending 32

def Enough (f : Supply) (i n : Nat) := ∀ j < n, Offered f (i+j)

def exit (pc : Nat) := pc = 0x1003da ∨ pc = 0x11e989 ∨ pc = 0x11e4c0

/-- One tick is one decoded mask instruction or one full, separate
idle excursion. It is not a host tick, or a count of interrupt instructions. -/
def advance (st d : Status) (f : Supply) (s : S) : Option S :=
  if s.pc = 0x1005f9 then wakeAt f s else step st d s

def follow (st d : Status) (f : Supply) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do follow st d f n (← advance st d f s)

/-- A legal run is assembled from whole or partial instruction trails
and actual timer returns. The mode conditions are proved, not guards. -/
inductive Path (st d : Status) (f : Supply) : Nat → S → S → Prop where
  | cpu {n s t} : Trail st d n s t → Path st d f n s t
  | irq {s t} : s.pc = 0x1005f9 → s.sp = 0x11af88 → 0 < s.reads → Mode (trap s) →
      (trap s).mem (trap s).rsp = 0x11e484 → Offered f (s.reads-1) →
      wakeAt f s = some t → Path st d f 1 s t
  | join {n s u k t} : Path st d f n s u → Path st d f k u t → Path st d f (n+k) s t

#print axioms resume
#print axioms follow
#print axioms Path

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
