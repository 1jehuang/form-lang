import FormLang.Stage2.SimdGuestSafetyStart
import FormLang.Stage2.SimdGuestCall

/-!
# Slot 37 safety and publication on the verified Linux seed

The named entry guards suffice even for arbitrary input words. Only the
publication theorem uses legal packet contents. Neither result assumes a
native replay, a status cell, or the successful execution of the module.
The verified image and the private host mapping and entry ABI remain
explicit. This is not a proof that the caller installed a particular RAM.
-/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost
open Host (Window Entry view)
open LinuxExec (State Steps returnIP)

/-- Every fetched row of the actual lowering is safe. Only the 22 source
registers and the lower half of host RAM need to be represented by words. -/
theorem Safety.reachable {s : Isa.MSt} {code : List Isa.Instr}
    (lower : NamedControl.lower B.entry = some code) (fit : Fits (NamedScalar.view 22 s)) :
    Backend.Rv64.ReachableSafe code LinuxSeed.guestWords 0 s := by
  obtain ⟨valid,rfl⟩ := NamedControl.lower_iff.mp lower
  have start (p : Cursor) : NamedControl.offset p p = 0 := Nat.sub_self _
  have checked := @Safety.entry (NamedScalar.view 22 s) valid ⟨[],rfl⟩ s rfl fit
  rw [start,Int.natCast_zero] at checked
  exact @checked

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {p : List Row} {raw : List Nat}
  {rows : List (List Nat)} {start n : Nat}

/-- The host's R14 covers more than `guestWords`. The smaller bound and
absence of ADD carry both follow from the source, not from native RET. -/
theorem safe_of_entry (ok : LinuxSeed.verify bs = true) (entry : Entry w x) : Safe w x := by
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  apply Safety.reachable lower
  exact ⟨fun i => entry.rel.word (r := i.val) (by omega),fun _ h => entry.rel.mword h⟩

/-- Identify the requested compact rows and the physical returned state. -/
theorem verified_run_of_entry (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (h : Input p raw) (hit : compact p = some rows)
    (data : At (view w x).mem 8500000 (reservation p raw)) :
    ∃ y, Invocation bs w x y ∧ Published rows (patched p raw) (view w y).mem :=
  verified_run ok entry (safe_of_entry ok entry) h hit data

/-- Legal input suffices. Both the mathematical result and the invocation
through RET are conclusions, with no supplied rows or execution. -/
theorem verified_legal_of_entry (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (h : Input p raw) (data : At (view w x).mem 8500000 (reservation p raw)) :
    ∃ rows y, runWords (reservation p raw) = some (rows,patched p raw) ∧
      Invocation bs w x y ∧ Published rows (patched p raw) (view w y).mem :=
  verified_legal ok entry (safe_of_entry ok entry) h data

/-- Any actual return agrees with the produced invocation, irrespective
of the observed native instruction count. -/
theorem verified_legal_return (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (h : Input p raw) (data : At (view w x).mem 8500000 (reservation p raw))
    (addr : LinuxSeed.address bs 37 = some (LinuxSeed.imageBase + start))
    (steps : Steps bs w.env start x returnIP y n) :
    ∃ rows, runWords (reservation p raw) = some (rows,patched p raw) ∧
      Invocation bs w x y ∧ Published rows (patched p raw) (view w y).mem := by
  obtain ⟨rows,z,agree,call,pub⟩ := verified_legal_of_entry ok entry h data
  cases call.unique ok addr steps
  exact ⟨rows,agree,call,pub⟩

end FormLang.Stage2.SimdGuest
