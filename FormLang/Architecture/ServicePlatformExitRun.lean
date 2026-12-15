import FormLang.Architecture.ServicePlatformInvoke

/-! Each exit INT after the two result stores. Keep the actual rejoined
user record for segment selectors and unmodeled registers. The interrupt
instruction was already decoded by Invoke.finish, so ip is the saved PC.
As for the yield gates, we assume successful privilege delivery with a
working TR and no IST. Only the stub fetch performs fresh supervisor walks.
The final state is still before the common CLD. -/
namespace FormLang.Architecture.ServicePlatformExitRun
open Backend.X64 BootByteWalk Sys.X86Trap
open ServicePlatformIntRun (Event)
open ServicePlatformIntFrame (hardware stub exited)
open ServicePlatformFirstData (replace)
open ServicePlatformFirstResume (Output)

/-- Only CF, ZF and DF are modeled by the guest. The projection retains
IF and the reserved bit from the paired initial 0x202 flags. -/
def flags (s : XSt) := 0x202 + s.cf.toNat + 64*s.zf.toNat + 1024*s.df.toNat

def user (u : St) (s : XSt) (ip : Nat) : St :=
  {u with gpr := s.r, rsp := s.r RSP / 8, rip := ip, rflags := flags s}

def source (u : St) (s : XSt) (ip : Nat) (m : Bytes) : St :=
  BootTSS.fromBytes m 0x1010c0 {user u s ip with mem := fun j => word m (8*j)}

/-- Do not add two to the continuation a second time. Check both the
mode of the guest machine and the observed user selector. -/
def deliverAt (i : Bool) (u : St) (s : XSt) (ip : Nat) (m : Bytes) (gf : Nat → Nat) : Option Event := do
  guard (ip = 0x200044 ∧ s.m.cr3 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096 ∧ s.m.cpl = 3 ∧ s.r RSP = 0x205000 ∧
    u.cs = 0x23 ∧ u.ss = 0x1b)
  let pc ← ServicePlatformIntRead.select m 129
  guard (word m 0x1010c4 = BootPair.token i + 16384)
  let v := source u s ip m
  let hw := Sys.X86Trap.deliver pc gf v
  let (vec,next,n) ← ServicePlatformIntStub.exitAt (ServiceHandoff.jobId i) hw.rip (hardware m v)
  guard (vec = 129)
  return ⟨{BootGate.push vec (BootGate.push 0 hw) with rip := next},stub n (8*v.rsp0) vec⟩

def deliver := deliverAt false

def eventAt (i : Bool) (u : St) (s : XSt) (m : Bytes) (gf : Nat → Nat) : Event :=
  let v := user u s 0x200044
  ⟨BootGate.enter (replace s m) i .exit v gf,exited m v⟩

def event := eventAt false

/-- Preserve the interrupted machine along with the physical frame.
Consume the already fetched first user instruction exactly once. -/
def finish (out : Output) (op : Guest.Shim.Op) (n : Nat) (b : Bytes) (gf : Nat → Nat)
    (fuel : Nat) : Option (XSt × Event) := do
  let (z,w) ← ServicePlatformShimStep.finish out op n b
  let (ip,s,m) ← ServicePlatformInvoke.finish fuel z w
  let e ← deliver out.user s ip m gf
  return (s,e)

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Sys.KBootPages.Tenant)
    (t : Sys.KBootPages.Tenant) (fuel : Nat) := do
  let out ← ServicePlatformRejoin.execute ram scratch gf ts t
  let (op,n,b) ← ServicePlatformRejoinFetch.fetch out
  finish out op n b gf fuel

end FormLang.Architecture.ServicePlatformExitRun
