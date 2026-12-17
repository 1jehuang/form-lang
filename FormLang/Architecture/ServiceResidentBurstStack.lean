import FormLang.Architecture.ServiceResidentBurstLoad
import FormLang.Architecture.ServiceResidentBurstStore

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

variable {b : ByteArray} {t : Tenant} {x : XSt}

theorem pushed (m : Bytes) (h : Ready b t x.m) (r : Nat)
    (safe : ∀ addr, (X86.xlate x.m (x.r RSP - 8) true).1 = some addr → reserved addr) :
    exec1 (.push r) (put m x) = put m (exec1 (.push r) x) := by
  have hr : Ready b t (x.set RSP (x.r RSP - 8)).m :=
    ServicePilotGprRestore.ready_withReg h _
  exact congrArg (fun s => {x with m := s}) (store_step m hr RSP r safe)

theorem popped (m : Bytes) (h : Ready b t x.m) (r : Nat)
    (safe : ∀ addr, (X86.xlate x.m (x.r RSP) false).1 = some addr → reserved addr) :
    exec1 (.pop r) (put m x) = put m (exec1 (.pop r) x) := by
  exact congrArg (fun s => ({x with m := s}).set RSP (x.r RSP + 8)) (load_step m h r RSP safe)

#print axioms pushed
#print axioms popped
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
