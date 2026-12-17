import FormLang.Architecture.ServiceResidentBurstWalk
import FormLang.Architecture.ServiceResidentBurstStart
import FormLang.Architecture.ServiceResidentBurstCache

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open X86
variable {b : ByteArray} {t : Tenant} {s : MSt} {p : Nat → Nat} {m n : Bytes}
  {va a l k i : Nat} {wr : Bool} {x y : XSt}
/-- PSC hit, cold start, fault and success have identical leaves and walk counts,
with the same exterior transformation on RAM. -/
theorem walkFrom (m : Bytes) (h : Ready b t s) (va : Nat) :
    X86.walkFrom (machine m s) va = walked m (X86.walkFrom s va) := by
  have cert := h.live.certified
  simp only [Sys.KBootPages.accept,Bool.and_eq_true] at cert
  have st : X86.start (machine m s) va = X86.start s va := rfl
  simp only [X86.walkFrom, st, base h va]
  exact walk m cert.1 t va _ _ _ _ s.mem (X86.start_le s va) h.live.tables

theorem missed (m : Bytes) (h : Ready b t s) (va : Nat) (wr : Bool) :
    X86.xmiss (machine m s) va wr = mapped m (X86.xmiss s va wr) := by
  simp only [X86.xmiss,walkFrom m h va,walked]
  cases hit : (X86.walkFrom s va).1 with
  | none => rfl
  | some L =>
    have prot := leaf h hit
    have ok : X86.allowed (machine m s) wr L.w L.u L.pk = X86.allowed s wr L.w L.u L.pk := rfl
    simp only [ok, inside _ _ prot]
    split
    · cases wr <;> simp only [mapped,Bool.false_eq_true,ite_false,ite_true,update _ _ prot] <;> rfl
    · rfl

theorem translate (m : Bytes) (h : Ready b t s) (va : Nat) (wr : Bool) :
    X86.xlate (machine m s) va wr = mapped m (X86.xlate s va wr) := by
  have hit : X86.hitOk (machine m s) va wr = X86.hitOk s va wr := rfl
  rw [X86.xlate,X86.xlate,hit]
  split
  · rfl
  · split
    · rfl
    · exact missed m h va wr

#print axioms walkFrom
#print axioms missed
#print axioms translate

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
