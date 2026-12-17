import FormLang.Architecture.ServiceResidentBurstTranslation
import FormLang.Architecture.ServiceResidentBurstReadback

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
open ServicePilotFetchResidue (xfetch fetchStep fmiss)
variable {b : ByteArray} {t : Tenant} {s : MSt} {x : XSt}

theorem fetch (m : Bytes) (h : Ready b t s) (va : Nat) :
    xfetch (machine m s) va = mapped m (xfetch s va) := by
  have lookEq : X86.look (machine m s).tlb (X86.pcid (machine m s)) (X86.vpn va) =
      X86.look s.tlb (X86.pcid s) (X86.vpn va) := rfl
  simp only [xfetch, lookEq]
  split
  · rfl
  split
  · rfl
  simp only [fmiss, walkFrom m h va, walked]
  cases hit : (X86.walkFrom s va).1 with
  | none => rfl
  | some L =>
    have ok : X86.fetchAllowed (machine m s) L.u L.nx =
        X86.fetchAllowed s L.u L.nx := rfl
    simp only [ok, inside _ _ (leaf h hit)]
    split <;> rfl

theorem live_text {ram : Bytes} (m : Bytes) (h : Ready b t x.m)
    (f : ServiceResidentCalls.Fetch resident ram x) :
    ServiceResidentCalls.Fetch resident ram (put m x) := by
  intro a lo hi
  obtain ⟨idA, step, byte⟩ := f a lo hi
  have low : 0x200000 ≤ cell a := by unfold cell; omega
  have high : cell a < 0x2001a2 := by unfold cell; omega
  have idC := (f _ low high).1
  have hc : reserved (cell a) := by unfold reserved; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [put, fetch m h, mapped, idA]
  · simp only [put, fetchStep, fetch m h, mapped, idC, inside _ _ hc]
    unfold fetchStep at step
    cases eq : xfetch x.m (cell a) with
    | mk pa rest =>
      rw [eq] at step idC
      change pa = some (cell a) at idC
      subst pa
      exact step
  · rw [internal m x (by unfold reserved; omega)]
    exact byte

#print axioms fetch
#print axioms live_text
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
