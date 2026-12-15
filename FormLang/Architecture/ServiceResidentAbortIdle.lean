import FormLang.Architecture.ServiceResidentTraffic
import FormLang.Architecture.ServiceResidentAbortCause

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf ServiceResidentWitnessElf.Traffic

/-- A finite low-byte refusal is a line error. For an infinite quiet prefix
`Traffic.no_idle_timeout` excludes either result. -/
theorem idle_error {s i j b} (p : Traffic.Poll s i (.idle b) j false) :
    ∃ n, j = i+n+1 ∧ Traffic.Quiet s false i n ∧ s (i+n) &&& 0x1e ≠ 0 ∧
      Traffic.idleAt s i n = 0x48b := by
  rw [Poll, ite_eq_left (by rfl)] at p
  obtain ⟨n, endAt, prior, stop⟩ := p
  refine ⟨n, endAt, ?_, ?_, stop⟩
  · intro k lt
    have h := prior k lt
    by_cases clean : s (i+k) &&& 0x1e = 0 <;> by_cases miss : s (i+k) &&& 1 = 0 <;>
      simp [idleAt, idle_pc, clean, miss] at h ⊢
  · intro clean
    by_cases miss : s (i+n) &&& 1 = 0 <;> simp [idleAt, idle_pc, clean, miss] at stop

/-- Controller-relative byte and branch facts only. XOR ECX,ECX occurs
both at the refusal stub and after IN, before the high-byte backedge.
The initial error goes via the stub, retry error and SUB exhaustion go
straight to the common return. No register liveness or reachability claim. -/
structure IntakeSites (u : Reader) : Prop where
  branches : Routes u
  refusal : u 0x48b 3 = 0xebc931 ∧ rel8 u 0x48d = 0x450
  nextByte : u 0x496 1 = 0xec ∧ u 0x49f 2 = 0xc931 ∧ rel8 u 0x4a4 = 0x428
  first : sample u 0x42a = ⟨0x1e,1,0x48b,0x48f,0x433⟩
  bounded : u 0x438 3 = 0x74c985 ∧ rel8 u 0x43a = 0x44b ∧ u 0x434 4 = 1000000
  retry : sample u 0x442 = ⟨0x1e,1,0x450,0x48f,0x44b⟩
  countdown : u 0x44b 4 = 0x7501ee83 ∧ rel8 u 0x44e = 0x440 ∧ 0x44e+2 = (0x450 : Nat)
  validMask : u 0x4a6 5 = 0x3e246cb70f ∧ u 0x4ab 5 = 0xd1f7f98944 ∧
    u 0x4b0 6 = 0x75e921ed8941 ∧ rel8 u 0x4b5 = 0x48b ∧
    u 0x4b7 5 = 0x840fed8566 ∧ rel32 u 0x4bb = 0x989
  starts : (headerSites.drop 7).map Site.init = [0x4de,0x788,0x7dd]
  partialRead : ∀ p ∈ headerSites.drop 7, p.fail = 0x450 ∧ p.tx = false ∧ verified u p = true

theorem intake_sites : IntakeSites (Traffic.read resident) := by
  refine ⟨routes, ?_, ⟨?_, routes.maskNext.2.2.2⟩, routes.mask,
    ⟨?_, routes.maskMode.1, routes.maskCount.1⟩, routes.maskRetry,
    ⟨?_, routes.maskCount.2.2, rfl⟩, ?_, rfl, ?packet⟩
  case packet =>
    intro p mem
    have site := inline_site (p := p) (List.mem_append_left _ (List.mem_of_mem_drop mem))
    refine ⟨?_, ?_, by simp [verified, site.1, site.2]⟩ <;>
      simp [headerSites] at mem <;> rcases mem with rfl | rfl | rfl <;> rfl
  all_goals
    unfold Traffic.read
    simp only [residentView.le]
    decide +kernel

#print axioms idle_error
#print axioms intake_sites
end FormLang.Architecture.ServiceResident.Abort
