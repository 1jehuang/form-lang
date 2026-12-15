import FormLang.Architecture.ServicePlatformSettleWarm
import FormLang.Architecture.ServicePlatformInitABI

/-! State shared by both end_service quota calls. The nested stack is the
    live interrupt stack, not the bootstrap stack. No caller register seed. -/
namespace FormLang.Architecture.ServicePlatformSettleABI
open Backend.X64 Sys.KBootQuota Sys.KAdmission
open ServicePlatformSettleWarm (All)

def slot (i : Bool) := Scrub.Low.stack (ServiceHandoff.jobId i)

def Frame (i : Bool) (x y : XSt) := ∀ a, a < 0x400000 →
  (a < slot i - 48 ∨ slot i + 8 ≤ a) → y.m.mem a = x.m.mem a

structure State (i : Bool) (x : XSt) (m : Mem) : Prop where
  sp : x.r RSP = slot i + 8
  all : All x
  words : ∀ r q, homeO r = some q → q ≠ 2 → q ≠ 6 → q ≠ 7 → x.r q < 2^64
  view : Quota.Low.View x m
  fits : Quota.Low.Fits m
  reservation : x.m.mem (8*Sys.KBootQuota.saved i) = m (Sys.KBootQuota.saved i)
  small : m (Sys.KBootQuota.saved i) < 2^64

def choose (i : Bool) (x : XSt) :=
  Dispatch.Low.put (Dispatch.Low.touch x 0x4001e0) 0x4001e0 (64 + 4*i.toNat)

def issue (i : Bool) (x : XSt) (pc : Nat) :=
  ServicePlatformInitABI.issue (Dispatch.Low.touch x (8*Sys.KBootQuota.saved i)) i pc

def finishPC (i : Bool) := if i then 0x1005e4 else 0x10055e
def stalePC (i : Bool) := if i then 0x10062f else 0x1005a9
def finishTarget (i : Bool) := if i then 0x117620 else 0x117000

end FormLang.Architecture.ServicePlatformSettleABI
