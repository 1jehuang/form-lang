import FormLang.Architecture.ServicePlatformIntRead
import FormLang.Architecture.ServicePlatformIntFrame
import FormLang.Architecture.ServicePlatformIntStub
import FormLang.Architecture.ServicePlatformUserFetch

/-! User INTs in the paired projection. Use the post-user-walk RAM
for the IDT, stable LIDT operand, TSS, and stack. No kernel image is
substituted at delivery. The model assumes a working TR, legal unpaged
projection of data operands, successful delivery with no IST and no
intervening writes. Stub fetches, unlike stack stores, use fresh walks.
The endpoint is the common label, before CLD or any handler instruction. -/
namespace FormLang.Architecture.ServicePlatformIntRun
open Backend.X64 BootByteWalk ServicePlatformFirstResume
open ServicePlatformIntFrame Sys.X86Trap

/-- Slot addresses are converted only at the byte-memory boundary. -/
def source (u : St) (m : Bytes) (len : Nat) : St :=
  BootTSS.fromBytes m 0x1010c0 { u with rip := u.rip + len, mem := fun j => word m (8*j) }

structure Event where
  trap : St
  ram : Bytes

/-- The normalized word view uses actual byte readback, including at
unaligned addresses. The slot model additionally retains the saved RSP
in slot units. As in BootGate.project, only DF is projected from RFLAGS. -/
def Event.kernel (e : Event) (s : XSt) :=
  ServicePlatformFirstData.replace (BootGate.project s e.trap) e.ram

/-- Apply the hardware pushes first. The certified stub decoder receives
the selected PC and bytes walked on the resulting RAM. No synthetic
error/vector word is placed on the byte stack until decode succeeds. -/
def deliverAt (i : Bool) (o : Output) (gf : Nat → Nat) (v len : Nat) (m : Bytes) : Option Event := do
  guard (v = 128 ∧ len = 2 ∧ cpl o.user = 3 ∧
    o.cpu.m.cr3 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096)
  let pc ← ServicePlatformIntRead.select m v
  let u := source o.user m len
  guard (word m 0x1010c4 = BootPair.token i + 16384)
  let hw := Sys.X86Trap.deliver pc gf u
  let (vec,next,n) ← ServicePlatformIntStub.runAt (ServiceHandoff.jobId i) hw.rip (hardware m u)
  guard (vec = v)
  let irq := { BootGate.push vec (BootGate.push 0 hw) with rip := next }
  return ⟨irq,stub n (8*u.rsp0) vec⟩

/-- The vector, instruction length and byte memory are the results of
the two user translations and the guest decoder. -/
def runAt (i : Bool) (o : Output) (gf : Nat → Nat) : Option Event := do
  let (.int v,len,m) ← ServicePlatformUserFetch.fetch o | none
  deliverAt i o gf v len m

/-- Original entry points specialize the same checked path to A. -/
def deliver (o : Output) (gf : Nat → Nat) (v len : Nat) (m : Bytes) : Option Event :=
  deliverAt false o gf v len m

def run (o : Output) (gf : Nat → Nat) : Option Event := runAt false o gf

end FormLang.Architecture.ServicePlatformIntRun
