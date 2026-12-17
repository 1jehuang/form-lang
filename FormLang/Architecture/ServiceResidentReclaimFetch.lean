import FormLang.Architecture.ServiceResidentReclaimPath

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

private theorem resetWidths : Scrub.reset.all (fun i => decide (blen i ≤ 12)) = true := by
  decide

/-- The live 12-byte window suffices even when its suffix extends beyond reset. -/
theorem fetched {p : Int} {t : XSt} {i}
    (d : ServicePlatformInitDecode.Instruction (Prime.image t.m.mem) 0x1006c0 Scrub.reset p i) :
    bodyFetch ⟨ServicePlatformInitPC.rip 0x1006c0 Scrub.reset p,t⟩ =
      some (withRel (relAt Scrub.reset p.toNat i) i,blen i) := by
  have f := d.fetch
  unfold fetchX at f
  split at f <;> try contradiction
  have width : blen i ≤ 12 := of_decide_eq_true
    (List.all_eq_true.mp resetWidths i (List.mem_of_getElem? f))
  let pc := ServicePlatformInitPC.rip 0x1006c0 Scrub.reset p
  obtain ⟨tail,h⟩ := ServiceResidentWipe.Scrub.window
    (rfl : ServiceLoader.block (Prime.image t.m.mem) pc (blen i) = _)
    (Nat.le_refl pc) (Nat.le_refl _) width
  have len : (ServiceLoader.block (Prime.image t.m.mem) pc (blen i)).length = blen i := by
    simp [ServiceLoader.block]
  rw [Nat.sub_self,List.drop_zero,List.take_of_length_le (Nat.le_of_eq len)] at h
  change dec (bytesOf (ServiceLoader.block (Prime.image t.m.mem) pc 12)) = _
  rw [h,bytesOf,List.map_append]
  exact d.decoded (bytesOf tail)

#print axioms fetched
end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
