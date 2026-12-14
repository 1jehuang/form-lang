import FormLang.Architecture.ServicePilotHandler
import FormLang.Architecture.ServicePilotPorts
import FormLang.Architecture.ServicePilotStubScan

/-! # Timer delivery to the pilot guest

`ServicePilotPitDeadline.Delivered`, `ServiceTimerChain` and `ServicePreempt`
take delivery of the timer as a premise. This file closes the part that is
derivable from pinned bytes and the X86 trap model:

* `masterBase`, `masterMask`: the 8259 master ICW2 and the final OCW1, decoded
  from the exact port trace `ServicePilotPorts.pic` (base 32, mask 0xfe).
* `pick`: 8259 fully nested priority (Intel 8259A data sheet, 231468): the
  lowest-numbered requested, unmasked line wins, vector = ICW2 base + line.
* `accept`: external-interrupt recognition at an instruction boundary
  (Intel SDM 325462 Vol. 3A §6.8.1, §6.9): only with RFLAGS.IF (bit 9) set,
  here at CPL 3, the PIC vector is delivered through the IDT as a hardware
  event (`sw = false`), i.e. `ServicePilotIDT.invoke`, which in turn is
  `Sys.X86Trap.deliver` on TSS RSP0 followed by the decoded stub.
* `timer`: with IRQ0 raised, IF = 1, CPL 3 (`cs = 0x23`) and the pilot TSS
  top `8*rsp0 = 0x10d000`, the next delivery is the timer gate: hardware
  enters `timer_gate` 0x100223 with the five-slot frame directly below
  RSP0, the stub bytes store only 0x10cfd0/0x10cfc8 and reach CLD, and the
  handler decision is `branch 32 ...` (EOI, DEC budget).

Explicit hardware premises (not derived):
* `irr 0 = true`: the PIT has raised IRQ0 into the master IRR (the 8254
  actually counting and the edge reaching the 8259 is `RateGenerator` /
  `Delivered` territory and stays open).
* The 8259 behaves as `pick` after the pinned programming (no spurious
  IRQ7, no slave cascade traffic, no pending ISR blocking IRQ0) and the CPU
  takes the interrupt at the next boundary (no NMI/SMI/exception first,
  no STI/MOV SS shadow). These are the meaning of `accept`, not theorems.
* Inherited from `ServicePilotIDT`/`ServicePilotHandler`: installed IDT, no
  IST, valid kernel segments, `Context`, root/peer job words. -/
namespace FormLang.Architecture.ServicePilotTimerDeliver
open Backend.X64 BootInterrupt BootPair BootGate ServicePilotPorts
open Sys.X86Trap (St cpl deliver)

/-- First write to the master data port after ICW1 is ICW2 (vector base). -/
def masterBase (t : ServicePilotPorts.Trace) : Option Nat :=
  (t.find? (·.1 == 0x21)).map (·.2.toNat)

/-- The last write to the master data port is the active OCW1 mask. -/
def masterMask (t : ServicePilotPorts.Trace) : Option Nat :=
  ((t.filter (·.1 == 0x21)).getLast?).map (·.2.toNat)

theorem pic_base : masterBase pic = some 32 := by decide
theorem pic_mask : masterMask pic = some 0xfe := by decide

/-- 8259 fully nested selection among requested lines `irr`. -/
def pick (base mask : Nat) (irr : Nat → Bool) : Option Nat :=
  ((List.range 8).find? (fun l => irr l && !mask.testBit l)).map (base + ·)

theorem pick_irq0 (irr : Nat → Bool) (h : irr 0 = true) : pick 32 0xfe irr = some 32 := by
  simp [pick, List.range_succ_eq_map, h]

def ifSet (u : St) : Bool := u.rflags / 512 % 2 == 1

/-- Vector the CPU acknowledges from the PIC at an instruction boundary in
user mode, or `none` if IF = 0, CPL ≠ 3 or no unmasked line is requested. -/
def acknowledged (irr : Nat → Bool) (u : St) : Option Nat := do
  guard (cpl u == 3 && ifSet u)
  let base ← masterBase pic
  let mask ← masterMask pic
  pick base mask irr

/-- Hardware recognition of a maskable interrupt from user mode. -/
def accept (b : ByteArray) (irr : Nat → Bool) (s : XSt) (u : St) (gf : Nat → Nat) : Option XSt :=
  (acknowledged irr u).bind fun v => ServicePilotIDT.invoke b v false s u gf

theorem masked (b : ByteArray) (irr : Nat → Bool) (s : XSt) (u : St) (gf : Nat → Nat)
    (h : ifSet u = false) : accept b irr s u gf = none := by
  have : acknowledged irr u = none := by simp [acknowledged, h, guard, failure]
  rw [accept, this, Option.bind_none]

theorem ack_irq0 (irr : Nat → Bool) (raised : irr 0 = true) (u : St)
    (user : cpl u = 3) (ie : ifSet u = true) : acknowledged irr u = some 32 := by
  have g : (cpl u == 3 && ifSet u) = true := by simp [user, ie]
  unfold acknowledged
  rw [pic_base, pic_mask, g]
  simp [pick_irq0 irr raised, guard]

/-- The PIC vector of IRQ0 is the timer gate vector, so the hardware path
reaches `ServicePilotIDT.invoke` for `.timer` (`userInt .timer = false`). -/
theorem accept_irq0 {b : ByteArray} (irr : Nat → Bool) (raised : irr 0 = true)
    (s : XSt) (u : St) (gf : Nat → Nat) (user : cpl u = 3) (ie : ifSet u = true) :
    accept b irr s u gf = ServicePilotIDT.invoke b (vector .timer) (BootIDT.userInt .timer) s u gf := by
  rw [accept, ack_irq0 irr raised u user ie, Option.bind_some]
  rfl

/-- Main result: IRQ0 at CPL 3 with IF = 1 enters `timer_gate` on the TSS
RSP0 stack, runs the scanned stub to CLD, and reaches the handler decision. -/
theorem timer {b : ByteArray} (ok : ServicePilotHandler.check b) (idt : ServicePilotIDT.check b)
    {s : XSt} (ctx : Context s false) (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (irr : Nat → Bool) (raised : irr 0 = true)
    (u : St) (cs : u.cs = 0x23) (ie : ifSet u = true) (top : 8*u.rsp0 = 0x10d000)
    (gf : Nat → Nat) :
    let hw := deliver (base+offset .timer) gf (prior s false u)
    hw.rip = 0x100223 ∧ 8*hw.rsp = 0x10d000 - 40 ∧ cpl hw = 0 ∧
    ServicePilotStubScan.run (b.extract 0x1223 0x123a) 3 ⟨hw.rip, 8*hw.rsp, []⟩ =
      some ⟨ServicePilotStubScan.stop, 0x10cfc8, [(0x10cfd0,0),(0x10cfc8,32)]⟩ ∧
    ∃ x, accept b irr s u gf = some x ∧ Saved x (save x) false ∧
      ServicePilotHandler.handle b x = some (ServicePilotHandler.branch 32 (s.m.mem 0x117000)
        (s.m.mem (token false+40)) (valid u.ss (8*u.rsp) u.rip)) := by
  intro hw
  have user : cpl u = 3 := by simp [cpl, cs]
  have top' : 8*(prior s false u).rsp0 = 0x10d000 := top
  have scan := ServicePilotStubScan.delivered .timer gf (prior s false u) top'
  have sc := ServicePilotStubScan.check_of_idt idt
  simp only [ServicePilotStubScan.check, beq_iff_eq] at sc
  refine ⟨rfl, ?_, by simp [hw, cpl, deliver, Sys.X86Trap.KCS], ?_, ?_⟩
  · show 8*((prior s false u).rsp0 - 5) = _
    change 8*u.rsp0 = _ at top'; simp only [prior]; omega
  · rw [sc]; exact scan
  · rw [accept_irq0 irr raised s u gf user ie]
    exact ServicePilotHandler.delivered ok idt ctx root peer .timer u cs top gf

#print axioms timer

end FormLang.Architecture.ServicePilotTimerDeliver
