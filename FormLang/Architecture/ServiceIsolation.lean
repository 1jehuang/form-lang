import FormLang.Architecture.ServiceCapstone

/-!
# Per-tenant observations and symbolic resource leakage

An observation is the tenant's reply plus its own body instruction count,
not wall time, aggregate work or the peer's receipt. The distinction matters:
`count_discloses` derives the bitset result from total guest work alone when
the public length is known. This is an information-flow counterexample for
that stronger observable, not an assertion of measurable elapsed time.
-/
namespace FormLang.Architecture.ServiceIsolation
open Sys KBootPages Backend.X64 Guest ServiceCertificate

def observation {b} (r : Runs b) : Tenant → KService.Response × Nat
  | .a => (Low.reply r.y, r.k)
  | .b => (Low.reply r.v, r.n)

theorem same {b b' t} (ok : ServiceCertificate.accept b) (ok' : ServiceCertificate.accept b')
    (sameJob : job b t = job b' t) (r : Runs b) (r' : Runs b') :
    observation r t = observation r' t := by
  have h := inputs ok t
  have h' := inputs ok' t
  rw [← sameJob] at h'
  cases t with
  | a =>
    have first := r'.first
    have chain := r'.chain
    rw [← sameJob] at first chain
    obtain ⟨res,k⟩ := BootPauseChain.isolation h h' r.first first r.chain chain
    exact Prod.ext res k
  | b =>
    have second := r'.second
    have trace := r'.trace
    rw [← sameJob] at second trace
    obtain ⟨res,k⟩ := BootPauseChain.same_body h h' r.second second r.trace trace
    exact Prod.ext res k

/-- Exact instructions of a returned bitset request, pauses excluded. -/
theorem counted {b t owner epoch bits x y n}
    (h : PairedService.Input b t (KBitset.request owner epoch bits))
    (fits : bits.length < 256) (e : Low.Entry b t (KBitset.request owner epoch bits) x)
    (r : Resume.Trace t (KBitset.request owner epoch bits).code.length 0 x Low.stop y n) :
    n = 7 + 21 * bits.length + 17 * bits.count true := by
  obtain ⟨⟨_,run,_⟩,_⟩ := Resume.every_return h e r
  exact Low.bitset_price h fits e run

theorem count_discloses {b t owner epoch bits x y n}
    (h : PairedService.Input b t (KBitset.request owner epoch bits))
    (fits : bits.length < 256) (e : Low.Entry b t (KBitset.request owner epoch bits) x)
    (r : Resume.Trace t (KBitset.request owner epoch bits).code.length 0 x Low.stop y n) :
    (n - (7 + 21 * bits.length)) / 17 = bits.count true := by
  rw [counted h fits e r, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

/-- The specialized loop has a length-only count, not just a lower maximum.
This quantifies over all completed runs for represented bitset inputs. -/
theorem specialized {E s bits p owner epoch x y n}
    (h : KInvoke.Loaded (KBitset.request owner epoch bits) p s) (fits : bits.length < 256)
    (span : ∀ j, j < bits.length → Win E (p+j)) (rel : Rel E s x)
    (r : XSteps BitsetPlan.image 0 x 14 y n) :
    n = 4 + 12*bits.length ∧ y.r 8 = 1 ∧ y.r 9 = bits.count true := by
  obtain ⟨_,v,_,path,stop,_,_,a,d⟩ := BitsetPlan.execute h fits span rel
  obtain ⟨rfl,rfl⟩ := ret_det stop r path
  exact ⟨rfl,a,d⟩

end FormLang.Architecture.ServiceIsolation
