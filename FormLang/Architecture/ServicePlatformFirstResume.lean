import FormLang.Architecture.ServicePlatformFirstData
import FormLang.Architecture.ServicePlatformFirstSplit
import FormLang.Architecture.ServicePlatformFirstSwitch
import FormLang.Architecture.ServicePlatformFirstWrites
import FormLang.Architecture.ServicePlatformFirstGDT

/-! First user return after start_service. Read the linked bytes in four
windows, in order, splitting at the CR3 change. The low supervisor walks
thread their A bits through both stores, including the unaligned TSS field.
The register machine and byte memory are separate until the restore view.
As in BootTSS and BootRestore, assume installed TR, successful segment
loads and flat, legal data accesses, without concurrent interference.
This is not a cache or fault model for instruction fetch or data accesses. -/
namespace FormLang.Architecture.ServicePlatformFirstResume
open Backend.X64 BootByteWalk
open Sys.KBootPages (Tenant le)
open ServicePlatformFirstSwitch ServicePlatformFirstSplit ServicePlatformFirstWrites
open ServicePlatformFirstData ServicePlatformFirstGDT ServicePlatformStepRead
open Sys.X86Trap (St)

/-- A window is used only if the walk succeeds and every byte matches. -/
def pull (t : Tenant) (pc n : Nat) (m : Bytes) (expected : ByteArray) :
    Option (ByteArray × Bytes) := do
  let (bs, next) ← gather t pc m n
  let code : ByteArray := ⟨bs.toArray⟩
  guard (code == expected)
  return (code, next)

/-- The next fetch switches to the low walk of A only on a matching root. -/
def underA (next : XSt) (m : Bytes) : Option (XSt × Bytes) :=
  if next.m.cr3 == Sys.KBootPages.root .a * 4096 then some (next,m) else none

/-- Execute MOV EAX, JMP, store current, load RCX from the live job,
then MOV CR3. The second read sees the first read's page-table marks. -/
def beginJob (t : Tenant) (x : XSt) (m : Bytes) : Option (XSt × Bytes) := do
  let (gate, m₁) ← pull t 0x10011b 10 m PairedImage.firstJob
  let selected := select x (le gate 1 4)
  let (code, m₂) ← pull t (0x100125 + le gate 6 4) 15 m₁ before
  let published := put m₂ (le code 4 4) (selected.r 0)
  let next := switch selected (word published (selected.r 0 + le code 11 1))
  underA next published

/-- Under root A, load the kernel stack, store RSP0, then lower RSP
onto the actual frame delivered to the slot-addressed restore. -/
def arm (x : XSt) (m : Bytes) : Option (XSt × Bytes) := do
  let (code, m₁) ← pull .a 0x100346 22 m after
  let raised := stack x (le code 3 4)
  let saved := put m₁ (le code 11 4) (raised.r RSP)
  let next := lower raised (le code 18 4)
  guard (next.r RSP == BootInterrupt.frame false)
  return (next, saved)

structure Output where
  cpu : XSt
  ram : Bytes
  user : St

/-- Check the live descriptor table, not the file's GDT. The pinned
six-byte GDTR contains the limit and 32-bit base encoded by LGDT. -/
def check (m : Bytes) (u : St) : Bool :=
  word m 0x1010a8 % 2^48 == 0x1010700037 &&
    BootIret.iretCheck (fun i => word m (0x101070+8*i)) (word m 0x1010a8 % 65536) 0 (fields u)

/-- Execute the live POPs, skip and IRET. Read RSP0 from the TSS for
subsequent delivery, independently of the scratch state's rsp0. -/
def restore (x : XSt) (m : Bytes) (scratch : St) : Option Output := do
  let (code, n) ← pull .a 0x10035c 39 m PairedImage.restoreBytes
  let cpu := replace x n
  let u ← BootRestore.executeCode code (BootRestore.view cpu false scratch)
  guard (check n u)
  return ⟨cpu, n, BootTSS.fromBytes n 0x1010c0 u⟩

def run (t : Tenant) (x : XSt) (m : Bytes) (scratch : St) : Option Output := do
  let (selected, n) ← beginJob t x m
  let (ready, p) ← arm selected n
  restore ready p scratch

end FormLang.Architecture.ServicePlatformFirstResume
