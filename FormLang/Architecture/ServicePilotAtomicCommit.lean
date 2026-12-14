import FormLang.Architecture.ServicePilotEnter
import FormLang.Architecture.ServicePilotHandler
import FormLang.Sys.KServiceMailboxCancel

/-! Interrupt masking on the checked pilot supervisor path, and its
consequence for `KServiceMailboxCancel`.

Checked facts (from bytes pinned by `ServicePilotIDT.check`,
`ServicePilotHandler.check`, `ServicePilotEnter.check`):
* every installed gate (timer 0x8e00, yield/exit 0xee00) has type 0xE, a
  64-bit interrupt gate, never 0xF (trap gate);
* the interrupt stubs (0x1223..0x123a), the common handler (0x1239..0x1307),
  the trace check (0x1506..0x151d) and enter_guest (0x140f..0x1506) contain no
  0xFB (STI) and no 0x9D (POPF) byte anywhere, so no decoding of them contains
  STI or POPF;
* the only 0xCF bytes are enter_guest offsets 76 and 91 (0x145b, 0x146a),
  each an immediate byte of `MOV EDI, 0x10cf50` (opcode 0xBF at 74, 89);
* the frame RFLAGS 0x202 (IF=1) takes effect only at the IRETQ reached by the
  final JMP of enter_guest, after the publish stores (`ServicePilotEnter.publish`).

Premises (Intel SDM 325462 rev. 084, Vol. 3A §6.8.1, §6.12.1.3, not derived
from the X86Trap model, whose `deliver` leaves `gf` open): delivery through a
type 0xE gate clears IF, and outside STI, POPF, IRET (and events this pilot
does not use: task switches, VM exits) an instruction does not set IF.

Gaps: the mailbox commit of `KServiceMailboxCancel` (271 slot bytes, 2 serial
bytes, linearization) is an abstract Sys model, not located in pilot bytes.
end_service (0x10051d) and the failed path (0x100629) are not byte-checked
here. NMI and SMI are not masked by IF and are excluded. -/
namespace FormLang.Architecture.ServicePilotAtomicCommit
open BootIDT BootGate
open Sys.KServiceMailboxCancel

/-- Opcode bytes that can set IF: STI, POPF, IRET. -/
def setsIF (x : UInt8) : Bool := x == 0xfb || x == 0x9d || x == 0xcf

/-- No STI or POPF byte at any offset. -/
def noStiPopf (c : ByteArray) : Bool := c.data.all fun x => x != 0xfb && x != 0x9d

/-- Offsets of possible IF-setting opcode bytes. -/
def ifSites (c : ByteArray) : List Nat :=
  c.data.toList.zipIdx.filterMap fun (x,i) => if setsIF x then some i else none

/-- Gate type nibble 0xE: 64-bit interrupt gate (0xF would be a trap gate). -/
def interruptGate (attr : Nat) : Prop := attr / 256 % 16 = 0xe

theorem gates {b : ByteArray} (ok : ServicePilotIDT.check b) (g : Gate) :
    let d := built b ServicePilotIDT.setup (0x102000 + 16*vector g)
    interruptGate d.attributes ∧ d.attributes / 32768 = 1 ∧ d.selector = 8 := by
  simp only [ServicePilotIDT.check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,t⟩,y⟩,e⟩,_⟩ := ok
  have desc := desc_of_sites ServicePilotIDT.setup (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t y e g
  simp only [desc,interruptGate]
  cases g <;> decide

theorem handler_masked {b : ByteArray} (ok : ServicePilotHandler.check b)
    (idt : ServicePilotIDT.check b) :
    ifSites (b.extract 0x1223 0x123a) = [] ∧ ifSites (b.extract 0x1239 0x1307) = [] ∧
      ifSites (b.extract 0x1506 0x151d) = [] := by
  simp only [ServicePilotHandler.check,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [ServicePilotIDT.check,Bool.and_eq_true,beq_iff_eq] at idt
  rw [ok.1.1,ok.1.2,idt.2]
  decide +kernel

theorem enter_masked {b : ByteArray} (ok : ServicePilotEnter.check b) :
    let c := ServicePilotEnter.code b
    noStiPopf c ∧ ifSites c = [76,91] ∧ c.get! 74 = 0xbf ∧ c.get! 89 = 0xbf ∧
      ServicePilotEnter.imm c (0x40f+75) = 0x10cf50 ∧
      ServicePilotEnter.imm c (0x40f+90) = 0x10cf50 := by
  rw [show ServicePilotEnter.code b = ServicePilotEnter.bytes from beq_iff_eq.mp ok]
  decide +kernel

/-- IF bit of an RFLAGS value. -/
def IF (r : Nat) : Bool := r / 512 % 2 == 1

theorem frame_flags : IF 0x202 = true := by decide

/-- IF at the boundary before commit micro-step `k`, for the commit run in
supervisor mode after an interrupt-gate delivery. `keep` is the SDM premise
instantiated with `noStiPopf`/`ifSites`: each micro-step before the final
IRETQ executes checked bytes without STI, POPF or IRET. -/
structure MaskedRun where
  ifAt : Nat → Bool
  entry : ifAt 0 = false
  keep : ∀ k, k + 1 < steps → ifAt k = false → ifAt (k+1) = false

/-- A maskable timer can abort at boundary `k` only before the commit, after
it, or where IF is set. -/
def Abortable (r : MaskedRun) (k : Nat) : Prop := k = 0 ∨ k = steps ∨ r.ifAt k = true

theorem masked (r : MaskedRun) : ∀ k, k < steps → r.ifAt k = false := by
  intro k
  induction k with
  | zero => intro _; exact r.entry
  | succ k ih => intro h; exact r.keep k h (ih (by omega))

/-- Under the SDM interrupt-gate premise `clears`, delivery leaves IF = 0;
this instantiates `MaskedRun.entry`. -/
theorem gate_entry (gf : Nat → Nat) (clears : ∀ x, IF (gf x) = false) (s : Sys.X86Trap.St)
    (pc : Nat) : IF (Sys.X86Trap.deliver pc gf s).rflags = false := clears _

/-- Only `k = 0` or `k = steps` are reachable for an abortable in-flight commit. -/
theorem reachable (r : MaskedRun) (f : Inflight) (h : Abortable r f.k) :
    f.k = 0 ∨ f.k = steps := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr h
  · have := f.le
    by_cases e : f.k = steps
    · exact .inr e
    · rw [masked r f.k (by omega)] at h; cases h

/-- Discharge of the partial-write premise: at a reachable abort either the
commit linearized, or nothing was written (old image, no serial bytes), so
abort equals the pre-commit device without discarding anything. -/
theorem atomic (r : MaskedRun) (f : Inflight) (h : Abortable r f.k) :
    (committed f ∧ abort f = Sys.KServiceMailbox.service f.base) ∨
      (f.k = 0 ∧ image f = Sys.KServiceSlotLayout.encode (Sys.KServiceMailbox.slot f.base f.i) ∧
        sent f = [] ∧ abort f = f.base) := by
  rcases reachable r f h with z | s
  · refine .inr ⟨z, by simp [image,z], by simp [sent,z], ?_⟩
    have : ¬ committed f := by simp [committed,z,steps]
    simp [abort,this]
  · exact .inl ⟨s, by simp [abort,committed,s]⟩

end FormLang.Architecture.ServicePilotAtomicCommit
