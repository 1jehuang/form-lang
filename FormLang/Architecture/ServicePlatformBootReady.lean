import FormLang.Architecture.ServicePlatformBootRun
import FormLang.Architecture.ServicePlatformSerialLate

/-! Sharp poll limits for a staged boot with empty DMA batches. -/
namespace FormLang.Architecture.ServicePlatformBootReady
open Backend.X64 Backend.X64ShippedAccept ServicePlatformBootRun ServicePlatformSerialCount

def world (initial : BootByteWalk.Bytes) (scratch : Sys.X86Trap.St) (gf lsr : Nat → Nat) : World :=
  ⟨staged, initial, [], ServiceModeSwitch.exampleInput, scratch, gf, lsr,
    List.replicate 782 (.a, []), [], .a⟩

private theorem criterion (initial scratch gf lsr) (limit : Nat) :
    (run (world initial scratch gf lsr) limit).isSome ↔ 119 ≤ hits lsr limit := by
  rw [accepted]
  simp only [world, ServiceModeSwitch.witness, List.length_replicate, true_and]

theorem ready (initial scratch gf) (limit : Nat) :
    (run (world initial scratch gf (fun _ => 32)) limit).isSome ↔ 119 ≤ limit := by
  rw [criterion]
  rw [hits, List.filter_eq_self.mpr, List.length_range]
  intro _ _
  decide

theorem stalled (initial scratch gf) (limit : Nat) :
    run (world initial scratch gf (fun _ => 0)) limit = none := by
  cases h : run (world initial scratch gf (fun _ => 0)) limit with
  | none => rfl
  | some _ =>
    have enough := (criterion _ _ _ _ _).mp (Option.isSome_of_eq_some h)
    rw [hits, List.filter_eq_nil_iff.mpr] at enough
    · simp at enough
    · intro _ _
      decide

theorem delayed (initial scratch gf) (d limit : Nat) :
    (run (world initial scratch gf (ServicePlatformSerialLate.stream d 119)) limit).isSome ↔
      d + 119 ≤ limit := by
  rw [criterion, ServicePlatformSerialLate.hits]
  omega

#print axioms ready
#print axioms stalled
#print axioms delayed
end FormLang.Architecture.ServicePlatformBootReady
