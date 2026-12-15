import FormLang.Architecture.ServicePlatformInitCode
import FormLang.Architecture.ServicePlatformCall
import FormLang.Backend.X64GuestRetAccess
import FormLang.Backend.X64QuotaAccess

/-! Physical caller invariant for the paired startup ledger. The same machine
passes from the 14-word reset into both launches. Caller setup projects the
absolute MOVs to a word map. CALL uses the low stack, and RET reads its
actual translated destination before the modeled RSP change. -/
namespace FormLang.Architecture.ServicePlatformInitABI
open Backend.X64 Sys.KBootQuota Sys.KAdmission

/-- All low words except the two reservations and the nested call/save area.
In particular the original start_service return PC must survive. -/
def Keep (a : Nat) := a < 0x400000 ∧ (a < 0x101000 ∨ 0x101010 ≤ a) ∧
  (a < 0x10cf08 ∨ 0x10cf40 ≤ a)

def Frame (x y : XSt) := ∀ a, Keep a → y.m.mem a = x.m.mem a

theorem Frame.trans {x y z : XSt} (h : Frame x y) (g : Frame y z) : Frame x z :=
  fun a ha => (g a ha).trans (h a ha)

/-- Caller, with the stack aligned after SUB RSP,8 and no nested CALL pending. -/
structure State (x : XSt) (m : Mem) : Prop where
  sp : x.r RSP = 0x10cf40
  stack : ∀ a, 0x10c000 ≤ a → a < 0x10d000 → ∀ w, Dispatch.Low.Hit x.m a w
  hot : Quota.Low.Hot x
  words : ∀ r q, homeO r = some q → x.r q < 2^64
  view : Quota.Low.View x m
  fits : Quota.Low.Fits m
  gas : ∀ i, x.m.mem (8*(data i + 2)) = m (data i + 2)
  reservation : ∀ i, x.m.mem (8*Sys.KBootQuota.saved i) = m (Sys.KBootQuota.saved i)

def flags (x : XSt) (cf zf : Bool) : XSt := {x with cf, zf}

/-- Successful CMP RAX,1, also the flags produced by XOR EDI,EDI. -/
def tested (x : XSt) := flags x false true

/-- CUR, capacity, load from the data arena, and save incremented reservation.
The associated launch evidence checks gas before the increment. -/
def prepare (x : XSt) (i : Bool) : XSt :=
  let v := x.m.mem (8*(data i + 2)) + 1
  let cur := X86.upd x.m.mem 0x4001e0 (64 + 4*i.toNat)
  let cap := X86.upd cur (0x600200 + 56*i.toNat) 257
  let mem := X86.upd cap (0x101000 + 8*i.toNat) v
  flags {x.set 0 v with m := {(x.set 0 v).m with mem}} (decide (x.m.mem (8*(data i + 2)) < 256)) false

/-- Reload the arguments from this caller and push this call's return PC. -/
def issue (x : XSt) (i : Bool) (pc : Nat) : XSt :=
  BootCallSite.call (Quota.Low.reenter i (tested x)) pc

/-- This is a projection of a successful return, not a fetch at the new PC. -/
def back (y : XSt) := exec1 .ret y

end FormLang.Architecture.ServicePlatformInitABI
