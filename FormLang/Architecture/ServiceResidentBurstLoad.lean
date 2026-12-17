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
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)

variable {b : ByteArray} {t : Tenant} {s : MSt} {x : XSt}

theorem load_step (m : Bytes) (h : Ready b t s) (rd ra : Nat)
    (safe : ∀ addr, (X86.xlate s (s.reg ra) false).1 = some addr → reserved addr) :
    (X86.step (.ld rd ra) (machine m s)).1 = machine m (X86.step (.ld rd ra) s).1 := by
  have reg : (machine m s).reg = s.reg := rfl
  simp only [X86.step, reg, translate m h, fill m h, mapped]
  generalize eq : X86.xlate s (s.reg ra) false = z at *
  obtain ⟨_ | addr, tl, w, mem⟩ := z
  · rfl
  · simp only [inside m mem (safe addr rfl)]
    rfl

theorem load_n (m : Bytes) (width rd ra : Nat) (h : Ready b t x.m)
    (safe : ∀ addr, (X86.xlate x.m (x.r ra) false).1 = some addr → reserved addr) :
    subLd width rd ra (put m x) = put m (subLd width rd ra x) := by
  have reg : (put m x).r ra = x.r ra := rfl
  have state : (put m x).m = machine m x.m := rfl
  simp only [subLd, reg, state, translate m h, fill m h, mapped]
  generalize eq : X86.xlate x.m (x.r ra) false = z at *
  obtain ⟨_ | addr, tl, w, mem⟩ := z
  · rfl
  · have prot := safe addr rfl
    have aligned : reserved (cell addr) := by
      unfold reserved at *
      unfold cell
      omega
    simp only [inside m mem aligned]
    rfl

#print axioms load_step
#print axioms load_n

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
