import FormLang.Architecture.ServicePlatformOnlineRaw
import FormLang.Architecture.ServicePlatformOnlineLimit
import FormLang.Architecture.ServicePlatformOnlineStream

/-! Budgeted execution from the original paired ELF to first debug OUT. -/
namespace FormLang.Architecture.ServicePlatformOnline
open Hardware Backend.X64ShippedImage
open BootSerialReturn (S)
open ServicePlatformBootRun (World)
open ServicePlatformTemplateRun (patch)
open ServicePlatformSerialCount (hits)

/-- Validate the supplied file before writing either request. The fixed
segments are charged on entry. Polling and dispatch use the remaining fuel,
not a pre-scan of the device stream or caller-supplied stopping points. -/
def meter (w : World) (fuel : Nat) : Option ((S × List ServiceDma.Reply) × Nat) :=
  if w.file == shipped then ServicePlatformOnlineRaw.raw (patch w) fuel else none

variable {w : World} {fuel limit left : Nat} {u : S} {rs : List ServiceDma.Reply}

theorem exact : meter w fuel = some ((u,rs),left) ↔
    ServicePlatformTemplateRun.run w ((fuel-28529)/3) = some (u,rs) ∧
    fuel = 28529 + 3*u.reads + left := by
  unfold meter ServicePlatformTemplateRun.run
  split
  · exact ServicePlatformOnlineRaw.exact
  · simp

theorem sound (ok : meter w fuel = some ((u,rs),left)) :
    ServicePlatformTemplateRun.Certified w ((fuel-28529)/3) u rs ∧ fuel = 28529 + 3*u.reads + left ∧
    28886 ≤ 28529 + 3*u.reads := by
  obtain ⟨ran,bill⟩ := exact.mp ok
  exact ⟨ServicePlatformTemplateRun.sound ran,bill,(ServicePlatformOnlineLimit.metered ran).2⟩

/-- Strictly less fuel refuses. Surplus fuel changes only the remainder,
not the observed machine, ordered DMA replies, wire, or host release. -/
theorem cutoff (ok : ServicePlatformTemplateRun.run w limit = some (u,rs)) (budget : Nat) :
    meter w budget = if 28529 + 3*u.reads ≤ budget
      then some ((u,rs),budget-(28529 + 3*u.reads)) else none := by
  have h := ServicePlatformOnlineLimit.cutoff ok budget
  split
  · rename_i le
    rw [ite_eq_left le] at h
    exact exact.mpr ⟨h,by omega⟩
  · rename_i lt
    rw [ite_eq_right lt] at h
    apply Option.ext
    rintro ⟨⟨a,b⟩,k⟩
    simp [exact,h]

theorem execute (w : World) (fuel : Nat) :
    (∃ u rs left, meter w fuel = some ((u,rs),left) ∧
      ServicePlatformTemplateRun.Certified w ((fuel-28529)/3) u rs ∧ fuel = 28529 + 3*u.reads + left) ↔
    w.file = shipped ∧ ServiceModeSwitch.Ready w.mode ∧ w.s.length = 782 ∧
      119 ≤ hits w.lsr ((fuel-28529)/3) := by
  rw [← ServicePlatformTemplateRun.execute]
  constructor
  · rintro ⟨a,b,_,ran,c,_⟩
    exact ⟨a,b,(exact.mp ran).1,c⟩
  · rintro ⟨a,b,ran,c⟩
    obtain ⟨rest,h⟩ := Nat.exists_eq_add_of_le (ServicePlatformOnlineLimit.metered ran).1
    exact ⟨a,b,rest,exact.mpr ⟨ran,h⟩,c,h⟩

/-- A bounded poll stream may instead be supplied. Do not query the caller
beyond its available prefix, including on an unsuccessful execution. -/
def run (w : World) (limit : Nat) : Option (S × List ServiceDma.Reply) :=
  (meter {w with lsr := ServicePlatformOnlineStream.clip w.lsr limit} (28529 + 3*limit)).map Prod.fst

theorem run_eq (w : World) (limit : Nat) : run w limit = ServicePlatformTemplateRun.run w limit := by
  have cap : (28529 + 3*limit - 28529)/3 = limit := by omega
  apply Option.ext
  rintro ⟨a,b⟩
  rw [run, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨u,rs⟩,k⟩,ran,eq⟩
    rw [← eq]
    have h := (exact.mp ran).1
    rw [cap, ServicePlatformOnlineStream.exact] at h
    exact h
  · intro ok
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (ServicePlatformOnlineLimit.fits ok)
    refine ⟨((a,b),k),exact.mpr ⟨?_,h⟩,rfl⟩
    rwa [cap, ServicePlatformOnlineStream.exact]

theorem ready (initial scratch gf) :
    let env := ServicePlatformBootReady.world initial scratch gf (fun _ => 32)
    let w := {env with file := shipped}
    ∃ u rs, ServicePlatformTemplateRun.Certified w 119 u rs ∧ u.reads = 119 ∧ ∀ fuel, meter w fuel =
      if 28886 ≤ fuel then some ((u,rs),fuel-28886) else none := by
  obtain ⟨a,b,ok,c,n,_⟩ := ServicePlatformTemplateRun.ready initial scratch gf
  refine ⟨a,b,c,n,fun budget => ?_⟩
  rw [cutoff ok, n]

#print axioms exact
#print axioms sound
#print axioms cutoff
#print axioms execute
#print axioms run_eq
#print axioms ready
end FormLang.Architecture.ServicePlatformOnline
