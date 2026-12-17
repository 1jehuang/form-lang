import FormLang.Architecture.ServiceResidentBurstDefs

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

variable {b : ByteArray} {t : Tenant} {s : MSt} {va : Nat}

open X86 X86.Ni Sys.KBootPages BootCacheLive BootCacheWalk in
theorem base (h : Ready b t s) (va : Nat) :
    (X86.start s va).2.1 = ServicePilotDenied.tbase t (X86.start s va).1 := by
  have cert := h.live.certified
  simp only [accept, Bool.and_eq_true] at cert
  have cached : ∀ k p, k ≤ 2 → s.psc (pcid s) k (pkey va k) = some p →
      p.1 = ServicePilotDenied.tbase t k := by
    intro k p hk hp
    have pref := h.psc va k p hk hp
    rw [h.live.activeRoot] at pref
    exact ServicePilotDenied.pre_base cert.1 t va k 3 true true false _ p
      (by decide) h.live.tables pref
  unfold X86.start
  split
  · next a w u x hit => exact cached 0 (a,w,u,x) (by decide) hit
  · split
    · next a w u x hit => exact cached 1 (a,w,u,x) (by decide) hit
    · split
      · next a w u x hit => exact cached 2 (a,w,u,x) (by decide) hit
      · exact h.live.activeRoot

theorem leaf (h : Ready b t s) {L : X86.Leaf}
    (hit : (X86.walkFrom s va).1 = some L) : reserved L.addr := by
  have own : privateByte t ((Sys.KBootPages.root t + 4) * 4096) := by
    unfold privateByte
    omega
  obtain ⟨v, l, i, hl, hi, eq⟩ :=
    (BootCacheData.walkFrom_private h.live h.psc va _ own).2 L hit
  apply table (t := v)
  unfold ServicePilotDenied.TableByte
  omega

#print axioms base
#print axioms leaf

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
