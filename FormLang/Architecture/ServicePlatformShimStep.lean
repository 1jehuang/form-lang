import FormLang.Architecture.ServicePlatformShimData
import FormLang.Architecture.ServicePlatformShimStack
import FormLang.Architecture.ServicePlatformShimFetch
import FormLang.Architecture.ServicePlatformShimWarm

/-! User continuation after the four-byte rejoin fetch. Registers and flags
have the same meaning as Guest.Shim. Every memory instruction uses fresh
walks of the threaded byte RAM. Cached translations and microarchitectural
effects are not used for these reads and writes. -/
namespace FormLang.Architecture.ServicePlatformShimStep
open Backend.X64 BootByteWalk
open ServicePlatformFirstResume (Output)
open ServicePlatformFirstData (replace)
open Sys.KBootPages (Tenant)
open Guest.Shim (Op)

abbrev Result := Nat × XSt × Bytes

/-- p is the next byte PC. Like the shim model, this is for the admitted
instruction shapes, non-wrapping addresses and uninterrupted execution. -/
def act (p : Nat) (x : XSt) (m : Bytes) : Op → Option Result
  | .load r d => do
      let (v,n) ← ServicePlatformShimData.load x.m (x.r 12 + d) m
      return (p, replace (x.set r v) n, n)
  | .call d => do
      guard (8 ≤ x.r RSP)
      let a := x.r RSP - 8
      let n ← ServicePlatformShimStack.push x.m a p m
      return (p+d, replace (x.set RSP a) n, n)
  | op => do
      let (q,y) ← Guest.Shim.step p x op
      return (q,y,m)

def step (pc : Nat) (x : XSt) (m : Bytes) : Option Result := do
  guard (x.m.cpl = 3)
  let (op,len,n) ← ServicePlatformShimFetch.fetch x.m.cr3 pc m
  act (pc+len) x n op

def run : Nat → Nat → XSt → Bytes → Option Result
  | 0, pc,x,m => some (pc,x,m)
  | n+1, pc,x,m => do
      let (q,y,b) ← step pc x m
      run n q y b

/-- Reuse the first decoded instruction, not a new fetch or a new guest.
The root and CPL come from the checked return. The PKRU setting is the
existing user projection's setting, not a hardware observation. -/
def beginJob (t : Tenant) (out : Output) (op : Op) (len : Nat) (m : Bytes) : Option Result := do
  guard (out.user.rip = 0x200002)
  guard (Sys.X86Trap.cpl out.user = 3)
  guard (op = .load 7 0 ∧ len = 4)
  let x := ServicePlatformShimWarm.userAt t out m
  guard (out.cpu.m.cr3 = x.m.cr3)
  act (out.user.rip+len) x m op

def finishJob (t : Tenant) (out : Output) (op : Op) (len : Nat) (m : Bytes) : Option (XSt × Bytes) := do
  let (p,x,n) ← beginJob t out op len m
  let (q,y,b) ← run 11 p x n
  guard (q = 0x200050)
  return (y,b)

def beginAt (out : Output) (op : Op) (len : Nat) (m : Bytes) : Option Result :=
  beginJob .a out op len m

def finish (out : Output) (op : Op) (len : Nat) (m : Bytes) : Option (XSt × Bytes) :=
  finishJob .a out op len m

/-- All PCs and states, not merely a fuel count. -/
inductive Path : Nat → XSt → Bytes → Nat → XSt → Bytes → Nat → Prop where
  | done {p x m} : Path p x m p x m 0
  | cons {p x m q y b r z c k} : step p x m = some (q,y,b) →
      Path q y b r z c k → Path p x m r z c (k+1)

theorem Path.exec {p x m q y b k} (h : Path p x m q y b k) : run k p x m = some (q,y,b) := by
  induction h with
  | done => rfl
  | cons eq _ ih => rw [run,eq]; exact ih

theorem Path.append {p x m q y b r z c k n}
    (l : Path p x m q y b k) (s : Path q y b r z c n) : Path p x m r z c (n+k) := by
  induction l with
  | done => exact s
  | cons eq _ ih => exact .cons eq (ih s)

#print axioms Path.exec
#print axioms Path.append
end FormLang.Architecture.ServicePlatformShimStep
