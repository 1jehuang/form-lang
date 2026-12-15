import FormLang.Architecture.ServicePlatformShimLoad

/-! Consume the decoded load at the saved PC and then fetch both remaining
header loads. The physical page supplies all three register values. -/
namespace FormLang.Architecture.ServicePlatformShimHeader
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformShimLive (Live data dataAt)
open ServicePlatformShimStep (act Path)
open ServicePlatformShimLoad (readAt load_at data_twice_at)

def oneAt (t : Tenant) (x : XSt) (m : Bytes) := readAt t x m 7 0
private def twoAt (t : Tenant) (x : XSt) (m : Bytes) := readAt t (oneAt t x m) (dataAt t m) 2 1
def headerAt (t : Tenant) (x : XSt) (m : Bytes) := readAt t (twoAt t x m) (dataAt t m) 1 2

/-- A read-only segment, including live states at both boundaries. -/
inductive ChainAt (t : Tenant) (m : Bytes) : Nat → XSt → Nat → XSt → Nat → Prop where
  | done {p x} : Live x m t → ChainAt t m p x p x 0
  | cons {p x q y r z k} : Live x m t → ServicePlatformShimStep.step p x m = some (q,y,m) →
      ChainAt t m q y r z k → ChainAt t m p x r z (k+1)

variable {t : Tenant} {m : Bytes} {p q r k n : Nat} {x y z : XSt}

theorem ChainAt.path (c : ChainAt t m p x q y k) : Path p x m q y m k := by
  induction c with
  | done => exact .done
  | cons _ eq _ ih => exact .cons eq ih

theorem ChainAt.live (c : ChainAt t m p x q y k) : Live y m t := by
  induction c with
  | done h => exact h
  | cons _ _ _ ih => exact ih

theorem ChainAt.append (c : ChainAt t m p x q y k) (d : ChainAt t m q y r z n) :
    ChainAt t m p x r z (n+k) := by
  induction c with
  | done => exact d
  | cons h eq _ ih => exact .cons h eq (ih d)

theorem issueChain_at (t : Tenant) {x m} (h : Live x m t) :
    act 0x200006 x m (.load 7 0) = some (0x200006,oneAt t x m,dataAt t m) ∧
    ChainAt t (dataAt t m) 0x200006 (oneAt t x m) 0x200010 (headerAt t x m) 2 := by
  obtain ⟨a,ha⟩ := load_at t h 0x200006 7 0 (by decide) (by decide) (by decide)
  change Live (oneAt t x m) (dataAt t m) t at ha
  obtain ⟨n,hn⟩ := load_at t ha 0x20000b 2 1 (by decide) (by decide) (by decide)
  rw [data_twice_at] at n hn
  change Live (twoAt t x m) (dataAt t m) t at hn
  obtain ⟨g,hg⟩ := load_at t hn 0x200010 1 2 (by decide) (by decide) (by decide)
  rw [data_twice_at] at g hg
  refine ⟨a,.cons (q := 0x20000b) ha ?_ (.cons hn ?_ (.done hg))⟩
  · rw [ha.code (op := .load 2 8) (n := 5) (by decide) (by decide) rfl]
    exact n
  · rw [hn.code (op := .load 1 16) (n := 5) (by decide) (by decide) rfl]
    exact g

theorem issue_at (t : Tenant) {x m} (h : Live x m t) :
    act 0x200006 x m (.load 7 0) = some (0x200006,oneAt t x m,dataAt t m) ∧
    Path 0x200006 (oneAt t x m) (dataAt t m) 0x200010 (headerAt t x m) (dataAt t m) 2 ∧
    Live (headerAt t x m) (dataAt t m) t := by
  obtain ⟨a,c⟩ := issueChain_at t h
  exact ⟨a,c.path,c.live⟩

private theorem inputs (t : Tenant) : PairedService.Input staged t (ServiceCertificate.job staged t) :=
  ServiceCertificate.inputs (Backend.X64StagedPolicy.staged_certificate
    Backend.X64ShippedPaired.staged_paired staged_receipt) t

theorem registers_at (t : Tenant) (x : XSt) (m : Bytes) (r : Nat) :
    (headerAt t x m).r r = if r = 1 then entry staged (root t + 4) 2
      else if r = 2 then entry staged (root t + 4) 1
      else if r = 7 then entry staged (root t + 4) 0 else x.r r := by
  simp only [headerAt,twoAt,oneAt,ServicePlatformShimLoad.readAt,ServicePlatformFirstData.replace,XSt.set,XSt.r,X86.upd]

theorem arguments_at (t : Tenant) (x : XSt) (m : Bytes) :
    (headerAt t x m).r 7 = (ServiceCertificate.job staged t).input.toNat ∧
    (headerAt t x m).r 2 = (ServiceCertificate.job staged t).code.length ∧
    (headerAt t x m).r 1 = (ServiceCertificate.job staged t).code.length := by
  simp only [registers_at,show (7:Nat) ≠ 1 by decide,show (7:Nat) ≠ 2 by decide,
    show (2:Nat) ≠ 1 by decide,↓reduceIte]
  exact ⟨(inputs t).input,(inputs t).count,(inputs t).gas⟩

theorem bounds_at (t : Tenant) (x : XSt) (m : Bytes) :
    (headerAt t x m).r 7 ≤ 255 ∧ (headerAt t x m).r 2 ≤ 256 ∧ (headerAt t x m).r 1 ≤ 256 := by
  obtain ⟨a,n,g⟩ := arguments_at t x m
  rw [a,n,g]
  exact ⟨Nat.le_of_lt_succ (UInt8.toNat_lt _),(inputs t).len,(inputs t).len⟩

def one (x : XSt) (m : Bytes) := oneAt .a x m
def header (x : XSt) (m : Bytes) := headerAt .a x m

abbrev Chain := ChainAt .a

theorem Chain.done (h : Live x m) : Chain m p x p x 0 := ChainAt.done h

theorem Chain.cons (h : Live x m) (eq : ServicePlatformShimStep.step p x m = some (q,y,m))
    (tail : Chain m q y r z k) : Chain m p x r z (k+1) := ChainAt.cons h eq tail

theorem Chain.path (c : Chain m p x q y k) : Path p x m q y m k :=
  ChainAt.path c

theorem Chain.live (c : Chain m p x q y k) : Live y m :=
  ChainAt.live c

theorem Chain.append (c : Chain m p x q y k) (d : Chain m q y r z n) :
    Chain m p x r z (n+k) :=
  ChainAt.append c d

theorem issueChain {x m} (h : Live x m) :
    act 0x200006 x m (.load 7 0) = some (0x200006,one x m,data m) ∧
    Chain (data m) 0x200006 (one x m) 0x200010 (header x m) 2 :=
  issueChain_at .a h

theorem issue {x m} (h : Live x m) :
    act 0x200006 x m (.load 7 0) = some (0x200006,one x m,data m) ∧
    Path 0x200006 (one x m) (data m) 0x200010 (header x m) (data m) 2 ∧
    Live (header x m) (data m) :=
  issue_at .a h

theorem registers (x : XSt) (m : Bytes) (r : Nat) :
    (header x m).r r = if r = 1 then entry staged (root .a + 4) 2
      else if r = 2 then entry staged (root .a + 4) 1
      else if r = 7 then entry staged (root .a + 4) 0 else x.r r :=
  registers_at .a x m r

theorem arguments (x : XSt) (m : Bytes) :
    (header x m).r 7 = (ServiceCertificate.job staged .a).input.toNat ∧
    (header x m).r 2 = (ServiceCertificate.job staged .a).code.length ∧
    (header x m).r 1 = (ServiceCertificate.job staged .a).code.length :=
  arguments_at .a x m

theorem bounds (x : XSt) (m : Bytes) :
    (header x m).r 7 ≤ 255 ∧ (header x m).r 2 ≤ 256 ∧ (header x m).r 1 ≤ 256 :=
  bounds_at .a x m

#print axioms ChainAt.path
#print axioms ChainAt.live
#print axioms ChainAt.append
#print axioms issueChain_at
#print axioms issue_at
#print axioms registers_at
#print axioms arguments_at
#print axioms bounds_at
#print axioms registers
#print axioms issue
#print axioms arguments
#print axioms bounds
end FormLang.Architecture.ServicePlatformShimHeader
