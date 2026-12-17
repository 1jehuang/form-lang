import FormLang.Architecture.ServiceResidentEchoFields

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem drop_bit {c : Core} {st d : Status} {i r : Nat} (text : Text c.base.m.mem) :
    At st d 6 c 0x11eaf0 i r (cleared c) (destination (cleared c).mask) i r := by
  intro ax cx dx z
  refine ⟨complement (sh c.bp), c.bp%2^32, dx, (cleared c).mask%2^16 == 0, ?_⟩
  refine logStep (at_11eaf0 text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11eaf5 text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11eaf7 text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11eaf9 text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11eafb text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11eaff text) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, point, cleared, sh, Nat.one_mul, Nat.mod_mod, destination, beq_iff_eq]
  split <;> rename_i h <;> simp only [h, ↓reduceIte] <;> rfl

#print axioms drop_bit

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
