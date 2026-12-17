import FormLang.Architecture.ServiceResidentEchoDrop

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem removing {c : Core} {st d : Status} {i r : Nat} (t : Text c.base.m.mem) :
    (At st d 4 c 0x11eaf0 i r c 0x11eafb i r) ∧
    (At st d 5 c 0x11eaf0 i r (cleared c) 0x11eaff i r) := by
  constructor
  · intro ax cx dx z
    refine ⟨complement (sh c.bp), c.bp%2^32, dx, if c.bp%2^32%32 == 0 then z else sh c.bp == 0, ?_⟩
    refine logStep (at_11eaf0 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eaf5 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eaf7 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eaf9 t) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, sh, Nat.one_mul, Nat.mod_mod]
  · intro ax cx dx z
    refine ⟨complement (sh c.bp), c.bp%2^32, dx, (cleared c).mask%2^16 == 0, ?_⟩
    refine logStep (at_11eaf0 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eaf5 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eaf7 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eaf9 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eafb t) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, cleared, sh, Nat.one_mul, Nat.mod_mod]

#print axioms removing

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
