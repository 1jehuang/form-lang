import FormLang.Architecture.ServiceResidentBurstTranslation

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open ServicePilotInvokeSafety (Private)

variable {b : ByteArray} {t : Tenant} {va k : Nat} {wr : Bool} {x : XSt}

theorem confined (pr : Private x wr va k) :
    ∀ addr, (X86.xlate x.m va wr).1 = some addr → reserved addr := by
  intro addr hit
  obtain ⟨a, _, span⟩ := pr.translated
  obtain ⟨own, _, first⟩ := span 0 (by decide)
  have eq : addr = a + 0 := Option.some.inj (hit.symm.trans first)
  exact eq.symm ▸ arena own

theorem preserve (m : Bytes) (h : Ready b t x.m) (pr : Private x wr va k) :
    Private (put m x) wr va k := by
  obtain ⟨a, aligned, span⟩ := pr.translated
  refine ⟨pr.quad, pr.aligned, a, aligned, ?_⟩
  intro i hi
  obtain ⟨own, isolated, hit⟩ := span i hi
  refine ⟨own, isolated, ?_⟩
  simp only [put, translate m h, mapped, hit]

#print axioms confined
#print axioms preserve

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
