import FormLang.Architecture.ServiceResidentBurstStack
import FormLang.Architecture.ServiceResidentBurstPrivate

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
open ServicePilotInvokeSafety (attempt Private)
variable {b : ByteArray} {t : Tenant} {x : XSt}

/-- The whole postinstruction state is transported. This covers the
fault branches of the memory operations without a no-fault premise. -/
theorem execute_op (m : Bytes) (h : Ready b t x.m) (op : XInstr)
    (safe : ∀ {wr va width}, attempt x op = some (wr,va,width) → Private x wr va width) :
    exec1 op (put m x) = put m (exec1 op x) := by
  cases op <;> try rfl
  case cmovb =>
    simp only [exec1, show (put m x).cf = x.cf from rfl]
    split <;> rfl
  case ld rd ra =>
    have eq := load_step m h rd ra (confined (safe (wr:=false) (va:=x.r ra) (width:=8) rfl))
    simp only [exec1, x86, show (put m x).m = machine m x.m from rfl, eq]
    rfl
  case st ra rs =>
    have eq := store_step m h ra rs (confined (safe (wr:=true) (va:=x.r ra) (width:=8) rfl))
    simp only [exec1, x86, show (put m x).m = machine m x.m from rfl, eq]
    rfl
  case push r =>
    exact pushed m h r (confined (safe (wr:=true) (va:=x.r RSP - 8) (width:=8) rfl))
  case pop r =>
    exact popped m h r (confined (safe (wr:=false) (va:=x.r RSP) (width:=8) rfl))
  case ldz k rd ra =>
    exact load_n m k rd ra h (confined (safe (wr:=false) (va:=x.r ra) (width:=k) rfl))
  case stn k ra rs =>
    exact store_n m k ra rs h (confined (safe (wr:=true) (va:=x.r ra) (width:=k) rfl))

#print axioms execute_op

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
