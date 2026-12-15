import FormLang.Architecture.ServicePlatformYieldCache
import FormLang.Architecture.ServicePlatformYieldSave
import FormLang.Architecture.ServicePlatformYieldRead

/-! Synchronous yield from the common interrupt label to form_dispatch.
Check entire linked blocks (including bytes not executed), not individual
instruction fetches. Thread the interrupted job's walk results and flat
accesses through its stack. The ABI uses an explicit warm supervisor
projection, not an inference about what a processor kept in its TLB. -/
namespace FormLang.Architecture.ServicePlatformYieldRun
open Backend.X64 ServicePlatformFirstResume
open BootByteWalk (Bytes word)
open ServicePlatformIntRun (Event)
open ServicePlatformFirstWrites (put)
open ServicePlatformYieldRead (block)
open BootWrapped (stack)
open BootInterrupt (frame)
open ServiceHandoff (jobId)

/-- The yield arm of trace only compares the vector and returns. -/
def traceHead : ByteArray := ⟨#[0x48,0x81,0xbc,0x24,0x80,0,0,0,0x80,0,0,0,0x74,0x7b]⟩

def traceAt (i : Bool) (m : Bytes) : Option Bytes := do
  let pushed := put m (stack i) 0x100295
  let (_, cmp) ← block (jobId i) 0x100383 14 pushed traceHead
  guard (word cmp (stack i + 128) == 128)
  let (_, ret) ← block (jobId i) 0x10040c 1 cmp ⟨#[0xc3]⟩
  guard (word ret (stack i) == 0x100295)
  return ret

/-- CLD is reflected at the argument boundary. No PIC output or tick
charge: only the synchronous yield branch can reach a result here. -/
def stageAt (i : Bool) (o : Output) (e : Event) : Option Bytes := do
  guard (e.trap.rip == 0x100239 && Sys.X86Trap.cpl e.trap == 0 &&
    o.cpu.m.cr3 == Sys.KBootPages.root (jobId i) * 4096 && 8*e.trap.rsp == frame i + 120)
  let (_, m) ← block (jobId i) 0x100223 237 e.ram PairedImage.interruptBytes
  guard (word m (frame i + 144) == 0x23)
  let s := ServicePlatformYieldSave.saveAt i m e.trap.gpr
  let job := word s BootInterrupt.current
  guard (job + 0x3f50 == frame i && word s (job + 8) == o.cpu.m.cr3 &&
    word s (frame i + 120) != 32)
  traceAt i s

/-- Live MOVs, then MOV RDX,RBX and the nonzero TEST before the CALL site.
Trace returns without changing RBX. Its stack word remains until the next CALL. -/
def argumentsAt (i : Bool) (o : Output) (e : Event) (m : Bytes) (job peer : Nat) : XSt :=
  let x := ServicePlatformFirstData.replace (e.kernel o.cpu) m
  let a := ((x.set RSP (frame i)).set 3 job).set 0 o.cpu.m.cr3
  { ((a.set 7 job).set 6 peer).set 2 job with df := false, cf := false, zf := false }

structure Issued where
  args : XSt
  ram : Bytes

/-- The actual CALL target is decoded, and its read follows the return-PC
store. The pre-CALL register view is for BootCallSite.issue, which performs
both the argument shifts and that same store in the word machine. -/
def callAt (i : Bool) (o : Output) (e : Event) (m : Bytes) : Option Issued := do
  let job := word m BootInterrupt.current
  guard (word m (frame i + 120) == 128 && BootInterrupt.valid (word m (frame i + 168))
    (word m (frame i + 160)) (word m (frame i + 136)) && job != 0)
  let a := argumentsAt i o e m job (word m (job + 16))
  let (code, before) ← block (jobId i) 0x100310 39 m PairedImage.callBytes
  let site ← BootCallSite.decode code
  let pushed := put before (stack i) site.returnPC
  let (_, after) ← block (jobId i) site.callee 73 pushed ⟨Dispatch.expected.toArray⟩
  return ⟨ServicePlatformYieldCache.projectAt i a, after⟩

def runAt (i : Bool) (o : Output) (e : Event) : Option Issued := do
  let m ← stageAt i o e
  callAt i o e m

def trace := traceAt false
def stage := stageAt false
def arguments := argumentsAt false
def call := callAt false
def run := runAt false

end FormLang.Architecture.ServicePlatformYieldRun
