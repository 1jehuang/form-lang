import FormLang.Architecture.ServicePlatformFirstEffect

namespace FormLang.Architecture.ServicePlatformUserTables
open BootByteWalk hiding put
open Sys.KBootPages ServicePlatformFirstWrites

/-- Both physical table blocks agree with the checked image modulo A/D bits. -/
def Tables (m : Bytes) : Prop := ∀ (t : Tenant) (l : Nat), l < 4 → ∀ i, i < 512 →
  X86.Ni.Same (word m ((root t + l) * 4096 + 8*i)) (expected t l i)

variable {initial ram m : Bytes}

theorem loaded (h : ServicePlatform.Handoff initial ram) : Tables ram := by
  intro t l hl i hi
  rw [ServicePlatform.tables h t l hl i hi,
    checked (Bool.and_eq_true_iff.mp Backend.X64ShippedAccept.staged_pages).1 t l hl i hi]
  exact X86.Ni.Same.refl _

theorem Tables.valid (h : Tables m) : ServicePlatformAccess.Valid m := by
  intro t l hl
  rw [show root t * 4096 + 4096*l = (root t+l)*4096 + 8*0 by omega]
  exact h t l (by omega) 0 (by decide)

theorem Tables.walk (h : Tables m) (v : Nat) (t : Tenant) :
    Tables (walkBytes v 3 (root t*4096) true true false m).2.2 := by
  intro u l hl i hi
  exact X86.Ni.Same.trans (ServicePlatformAccess.same m v 3 (root t) true true false
    (root u + l) i hi) (h u l hl i hi)

theorem Tables.post (h : Tables m) (t : Tenant) : Tables (ServiceSupervisor.postRam m t) := by
  have next := h.walk 0 t
  rw [ServiceSupervisor.walk_same t 0 (by decide) (h.valid t)] at next
  exact next

theorem Tables.write (h : Tables m) (a v : Nat)
    (off : a+8 ≤ 0x103000 ∨ 0x107000 ≤ a ∧ a+8 ≤ 0x10d000 ∨ 0x111000 ≤ a) :
    Tables (put m a v) := by
  have frame (p n : Nat) (sep : p+n ≤ a ∨ a+8 ≤ p) :
      readLE (put m a v) p n = readLE m p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [readLE, readLE.eq_2 m p n, ServicePlatformFirstWrites.off m a v p (by omega),
        ih _ (by omega)]
  intro t l hl i hi
  have roots : root t = 259 ∨ root t = 269 := by cases t <;> decide
  rw [word, frame _ 8 (by omega)]
  exact h t l hl i hi

theorem Tables.finish (h : Tables m) (t : Tenant) :
    Tables (ServicePlatformFirstEffect.finalRam t m) := by
  have published := ((h.post t).post t).write 0x101128 0x109000 (by decide)
  exact ((published.post .a).write 0x1010c4 0x10d000 (by decide)).post .a

end FormLang.Architecture.ServicePlatformUserTables
