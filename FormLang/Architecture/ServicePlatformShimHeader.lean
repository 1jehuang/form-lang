import FormLang.Architecture.ServicePlatformShimLoad

/-! Consume the decoded load at the saved PC and then fetch both remaining
header loads. The physical page supplies all three register values. -/
namespace FormLang.Architecture.ServicePlatformShimHeader
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformShimLive (Live data)
open ServicePlatformShimStep (act Path)
open ServicePlatformShimLoad (read load data_twice)

def one (x : XSt) (m : Bytes) := read x m 7 0
private def two (x : XSt) (m : Bytes) := read (one x m) (data m) 2 1
def header (x : XSt) (m : Bytes) := read (two x m) (data m) 1 2

theorem issue {x m} (h : Live x m) :
    act 0x200006 x m (.load 7 0) = some (0x200006,one x m,data m) ∧
    Path 0x200006 (one x m) (data m) 0x200010 (header x m) (data m) 2 ∧
    Live (header x m) (data m) := by
  obtain ⟨a,ha⟩ := load h 0x200006 7 0 (by decide) (by decide) (by decide)
  change Live (one x m) (data m) at ha
  obtain ⟨n,hn⟩ := load ha 0x20000b 2 1 (by decide) (by decide) (by decide)
  rw [data_twice] at n hn
  change Live (two x m) (data m) at hn
  obtain ⟨g,hg⟩ := load hn 0x200010 1 2 (by decide) (by decide) (by decide)
  rw [data_twice] at g hg
  refine ⟨a,.cons (q := 0x20000b) (y := two x m) (b := data m) ?_ (.cons ?_ .done),hg⟩
  · rw [ha.code (op := .load 2 8) (n := 5) (by decide) (by decide) rfl]
    exact n
  · rw [hn.code (op := .load 1 16) (n := 5) (by decide) (by decide) rfl]
    exact g

private theorem inputs : PairedService.Input staged .a (ServiceCertificate.job staged .a) :=
  ServiceCertificate.inputs (Backend.X64StagedPolicy.staged_certificate
    Backend.X64ShippedPaired.staged_paired staged_receipt) .a

theorem registers (x : XSt) (m : Bytes) (r : Nat) :
    (header x m).r r = if r = 1 then entry staged (root .a + 4) 2
      else if r = 2 then entry staged (root .a + 4) 1
      else if r = 7 then entry staged (root .a + 4) 0 else x.r r := by
  simp only [header,two,one,ServicePlatformShimLoad.read,ServicePlatformFirstData.replace,XSt.set,XSt.r,X86.upd]

theorem arguments (x : XSt) (m : Bytes) :
    (header x m).r 7 = (ServiceCertificate.job staged .a).input.toNat ∧
    (header x m).r 2 = (ServiceCertificate.job staged .a).code.length ∧
    (header x m).r 1 = (ServiceCertificate.job staged .a).code.length := by
  simp only [registers,show (7:Nat) ≠ 1 by decide,show (7:Nat) ≠ 2 by decide,
    show (2:Nat) ≠ 1 by decide,↓reduceIte]
  exact ⟨inputs.input,inputs.count,inputs.gas⟩

theorem bounds (x : XSt) (m : Bytes) :
    (header x m).r 7 ≤ 255 ∧ (header x m).r 2 ≤ 256 ∧ (header x m).r 1 ≤ 256 := by
  obtain ⟨a,n,g⟩ := arguments x m
  rw [a,n,g]
  exact ⟨Nat.le_of_lt_succ (UInt8.toNat_lt _),inputs.len,inputs.len⟩

#print axioms registers
#print axioms issue
#print axioms arguments
#print axioms bounds
end FormLang.Architecture.ServicePlatformShimHeader
