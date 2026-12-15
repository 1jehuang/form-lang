import FormLang.Architecture.ServicePlatformYieldRead

/-! Follow the dispatcher branch to the selected job. Start with the aligned byte image of
its actual result. Walk the first window under the old root, then switch using the
record in that image. In particular the publication precedes the root read.
As for the first job, assume stable TR, successful segment loads, legal flat
data operations and no asynchronous interference. The indexed register view
acquires the walked byte memory only at the restore boundary. -/
namespace FormLang.Architecture.ServicePlatformPeerResume
open Backend.X64 BootByteWalk
open Sys.KBootPages (le)
open ServicePlatformFirstSplit ServicePlatformFirstSwitch ServicePlatformFirstWrites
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
  let published := put n (le code 4 4) (w.r 0)
  let next := switch w (word published (w.r 0 + le code 11 1))
  guard (next.m.cr3 == root (jobId i) * 4096)
  return (next,published)

def armAt (i : Bool) (x : XSt) (m : Bytes) : Option (XSt × Bytes) := do
  let (code, n) ← block (jobId i) 0x100346 22 m after
  let raised := stack x (le code 3 4)
  let saved := put n (le code 11 4) (raised.r RSP)
  let next := lower raised (le code 18 4)
  guard (next.r RSP == BootInterrupt.frame i)
  return (next,saved)

def restoreAt (i : Bool) (x : XSt) (m : Bytes) (scratch : St) : Option Output := do
  let (code, n) ← block (jobId i) 0x10035c 39 m PairedImage.restoreBytes
  let cpu := ServicePlatformFirstData.replace x n
  let u ← BootRestore.executeCode code (BootRestore.view cpu i scratch)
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
