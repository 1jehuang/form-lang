import FormLang.Architecture.ServicePlatformYieldCache
import FormLang.Architecture.ServicePlatformYieldSave
import FormLang.Architecture.ServicePlatformYieldRead

/-! Successful synchronous first yield, from the common interrupt label to
form_dispatch. Check entire linked blocks (including bytes not executed), not
individual instruction fetches. Thread the root-A walk results and flat data
accesses through the real stack. The ABI uses the explicit warm supervisor
projection below, not an inference about what a processor kept in its TLB. -/
namespace FormLang.Architecture.ServicePlatformYieldRun
open Backend.X64 ServicePlatformFirstResume
open BootByteWalk (Bytes word)
open ServicePlatformIntRun (Event)
open ServicePlatformFirstWrites (put)

/-- The yield arm of trace only compares the vector and returns. -/
def traceHead : ByteArray := ⟨#[0x48,0x81,0xbc,0x24,0x80,0,0,0,0x80,0,0,0,0x74,0x7b]⟩

def trace (m : Bytes) : Option Bytes := do
  let pushed := put m 0x10cf48 0x100295
  let (_, cmp) ← ServicePlatformYieldRead.pull 0x100383 14 pushed traceHead
  guard (word cmp (0x10cf48 + 128) == 128)
  let (_, ret) ← ServicePlatformYieldRead.pull 0x10040c 1 cmp ⟨#[0xc3]⟩
  guard (word ret 0x10cf48 == 0x100295)
  return ret

/-- CLD is reflected at the argument boundary. No PIC output or tick
charge: only the synchronous yield branch can reach a result here. -/
def stage (o : Output) (e : Event) : Option Bytes := do
  guard (e.trap.rip == 0x100239 && Sys.X86Trap.cpl e.trap == 0 &&
    o.cpu.m.cr3 == 0x103000 && 8*e.trap.rsp == 0x10cfc8)
  let (_, m) ← ServicePlatformYieldRead.pull 0x100223 237 e.ram PairedImage.interruptBytes
  guard (word m 0x10cfe0 == 0x23)
  let s := ServicePlatformYieldSave.save m e.trap.gpr
  let job := word s BootInterrupt.current
  guard (job + 0x3f50 == 0x10cf50 && word s (job + 8) == o.cpu.m.cr3 &&
    word s 0x10cfc8 != 32)
  trace s

/-- Live MOVs, then MOV RDX,RBX and the nonzero TEST before the CALL site.
Trace returns without changing RBX. Its stack word remains until the next CALL. -/
def arguments (o : Output) (e : Event) (m : Bytes) (job peer : Nat) : XSt :=
  let x := ServicePlatformFirstData.replace (e.kernel o.cpu) m
  let a := ((x.set RSP 0x10cf50).set 3 job).set 0 o.cpu.m.cr3
  { ((a.set 7 job).set 6 peer).set 2 job with df := false, cf := false, zf := false }

structure Issued where
  args : XSt
  ram : Bytes

/-- The actual CALL target is decoded, and its read follows the return-PC
store. The pre-CALL register view is for BootCallSite.issue, which performs
both the argument shifts and that same store in the word machine. -/
def call (o : Output) (e : Event) (m : Bytes) : Option Issued := do
  let job := word m BootInterrupt.current
  guard (word m 0x10cfc8 == 128 &&
    BootInterrupt.valid (word m 0x10cff8) (word m 0x10cff0) (word m 0x10cfd8) && job != 0)
  let a := arguments o e m job (word m (job + 16))
  let (code, before) ← ServicePlatformYieldRead.pull 0x100310 39 m PairedImage.callBytes
  let site ← BootCallSite.decode code
  let pushed := put before 0x10cf48 site.returnPC
  let (_, after) ← ServicePlatformYieldRead.pull site.callee 73 pushed ⟨Dispatch.expected.toArray⟩
  return ⟨ServicePlatformYieldCache.project a, after⟩

def run (o : Output) (e : Event) : Option Issued := do
  let m ← stage o e
  call o e m

end FormLang.Architecture.ServicePlatformYieldRun
