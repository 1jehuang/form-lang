import FormLang.Architecture.ServiceResidentInterruptDecode
import FormLang.Architecture.ServiceResidentInterruptReference
import FormLang.Architecture.ServiceResidentInterruptFetch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickReplay (Segment Match)
open ServicePilotTickSync (Sync)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPrefix (One Two)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Template Path Reference)
open Fence (Outside Alike Probes)
open ServicePilotTickPoint (Point Inactive)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}

/-- Index counts Invoke instructions only. The two clocks can stand
still independently: two IRQs can retire at the same instruction index. -/
structure Mark where
  restore : St
  pc : Nat
  cpu : XSt
  index : Nat
  credit : Nat

def start (s : ServicePilotHistory.Setup) (c : XSt) (q : Request) (u : St) : Mark :=
  ⟨u,0x200030,ServicePilotCallWarm.post (entryState s c q u),0,3⟩

def events : {n : Nat} → Pattern n → List (Nat × Tick)
  | _, .quiet => []
  | _, .once a i _ => [(i,a)]
  | _, .twice a d i j _ => [(i,a),(i+j,d)]

/-- A timer-free stretch. Keep both endpoints even for an empty stretch. -/
structure Line (a h : Mark) : Prop where
  order : a.index ≤ h.index
  live : Live a.pc a.cpu h.pc h.cpu (h.index - a.index)
  restore : h.restore = a.restore
  credit : h.credit = a.credit

/-- One concrete dispatch and restore; no user instruction is charged.
The resumed point is the one supplied by One or Two in the chosen path. -/
structure Change (cl : SafeCall ram s c q next b u z o n)
    (a : Mark) (t : Tick) (h : Mark) : Prop where
  same : h.index = a.index
  address : h.pc = a.pc
  debit : h.credit + 1 = a.credit
  left : 0 < h.credit
  switched : Switch ram s t a.restore a.pc a.cpu h.credit h.cpu h.restore
  point : ∃ y, Point cl h.restore h.credit h.pc y h.cpu h.index

/-- An exact unrolled history of the live user spans and continuing IRQs.
Log entries use absolute instruction offsets, not gaps. -/
inductive Track (cl : SafeCall ram s c q next b u z o n) :
    Mark → List (Nat × Tick) → Mark → Prop where
  | done {a h} (line : Line a h) : Track cl a [] h
  | tick {a h l e t ts} (line : Line a h) (jump : Change cl h t l)
      (tail : Track cl l ts e) : Track cl a ((h.index,t)::ts) e

/-- A cut before any interrupt, or after at least one actual reload. -/
inductive Located (cl : SafeCall ram s c q next b u z o n) (a : Mark) : Prop where
  | first (frame : a.restore = u) (full : a.credit = 3)
      (seg : Segment (entryState s c q u) a.pc a.cpu a.index)
  | afterTick {y : XSt} (point : Point cl a.restore a.credit a.pc y a.cpu a.index)

def Sound (cl : SafeCall ram s c q next b u z o n) (a : Mark) : Prop :=
  Located cl a ∧ Outside (entryState s c q u) a.cpu

theorem begin_at (cl : SafeCall ram s c q next b u z o n) : Sound cl (start s c q u) :=
  ⟨.first rfl rfl .done, reference cl .done⟩

#print axioms begin_at

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
