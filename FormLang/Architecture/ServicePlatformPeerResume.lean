import FormLang.Architecture.ServicePlatformYieldRead

/-! Follow the dispatcher branch to the selected job. Start with the aligned byte image of
its actual result. Walk the first window under the old root, then switch using the
record in that image. In particular the publication precedes the root read.
As for the first job, assume stable TR, successful segment loads, legal flat
data operations and no asynchronous interference. The indexed register view
acquires the walked byte memory only at the restore boundary. -/
namespace FormLang.Architecture.ServicePlatformPeerResume
open Backend.X64 BootByteWalk
open ServicePlatformFirstSplit
open ServicePlatformFirstResume (Output check)
open ServicePlatformYieldRead (block)
open Sys.X86Trap (St)
open BootPair (token)
open ServiceHandoff (jobId)
open Sys.KBootPages (root)

/-- `i` is the target. The branch and the root read still use the old job. -/
def beginJobAt (i : Bool) (w : XSt) (m : Bytes) : Option (XSt × Bytes) := do
  guard (w.m.cr3 == root (jobId (!i)) * 4096 && w.r 0 == token i)
  let (code, n) ← block (jobId (!i)) 0x100337 15 m before
  let (next,published) ← ServicePlatformSwitchStep.window 0x100337 0x100346 3 code w n
  guard (next.m.cr3 == root (jobId i) * 4096)
  return (next,published)

def armAt (i : Bool) (x : XSt) (m : Bytes) : Option (XSt × Bytes) := do
  let (code, n) ← block (jobId i) 0x100346 22 m after
  let (next,saved) ← ServicePlatformSwitchStep.window 0x100346 0x10035c 3 code x n
  guard (next.r RSP == BootInterrupt.frame i)
  return (next,saved)

def restoreAt (i : Bool) (x : XSt) (m : Bytes) (scratch : St) : Option Output := do
  let (code, n) ← block (jobId i) 0x10035c 39 m PairedImage.restoreBytes
  let cpu := ServicePlatformFirstData.replace x n
  let u ← ServicePlatformSwitchReturn.restore code cpu i scratch
  guard (check n u)
  return ⟨cpu,n,BootTSS.fromBytes n 0x1010c0 u⟩

def runAt (i : Bool) (w : XSt) (scratch : St) : Option Output := do
  let (switched, n) ← beginJobAt i w (ServicePlatformInitBytes.byte w)
  let (ready, p) ← armAt i switched n
  restoreAt i ready p scratch

def beginJob := beginJobAt true
def arm := armAt true
def restore := restoreAt true
def run := runAt true

end FormLang.Architecture.ServicePlatformPeerResume
