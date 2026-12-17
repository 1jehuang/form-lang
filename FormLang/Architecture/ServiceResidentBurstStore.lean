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
variable {b : ByteArray} {t : Tenant} {s : MSt} {x : XSt}

theorem store_step (m : Bytes) (h : Ready b t s) (ra rs : Nat)
    (safe : ∀ addr, (X86.xlate s (s.reg ra) true).1 = some addr → reserved addr) :
    (X86.step (.st ra rs) (machine m s)).1 = machine m (X86.step (.st ra rs) s).1 := by
  have reg : (machine m s).reg = s.reg := rfl
  simp only [X86.step, reg, translate m h, fill m h, mapped]
  generalize eq : X86.xlate s (s.reg ra) true = out at safe ⊢
  obtain ⟨_ | addr, tl, w, mem⟩ := out
  · rfl
  · simp only [machine, update m mem (safe addr rfl)]
    <;> rfl

theorem store_n (m : Bytes) (width ra rs : Nat) (h : Ready b t x.m)
    (safe : ∀ addr, (X86.xlate x.m (x.r ra) true).1 = some addr → reserved addr) :
    subSt width ra rs (put m x) = put m (subSt width ra rs x) := by
  have reg : (put m x).r = x.r := rfl
  have st : (put m x).m = machine m x.m := rfl
  simp only [subSt, reg, st, translate m h, fill m h, mapped]
  generalize eq : X86.xlate x.m (x.r ra) true = out at safe ⊢
  obtain ⟨_ | addr, tl, w, mem⟩ := out
  · rfl
  · have prot : reserved (cell addr) := by
      have ha := safe addr rfl
      unfold reserved at ha ⊢
      unfold cell
      omega
    simp only [put, machine, inside m mem prot, update m mem prot]
    <;> rfl

#print axioms store_step
#print axioms store_n
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
