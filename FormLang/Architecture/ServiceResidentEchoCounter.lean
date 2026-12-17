import FormLang.Architecture.ServiceResidentEchoShape
namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

variable {c : Core} {st d : Status} {i r cx : Nat}

theorem limit (t : Text c.base.m.mem) : PollAt st d 2 c 0x11ea3b i r cx 0x11ea4f i 1000000 := by
  intro ax dx z
  refine ⟨ax, dx, z, ?_⟩
  refine logStep (at_11ea3b t) rfl (by decide) rfl trivial ?_
  exact logStep (at_11ea40 t) rfl (by decide) rfl trivial rfl

theorem mode (t : Text c.base.m.mem) (h : c.si = 0) :
    PollAt st d 3 c 0x11e0ea i r cx 0x11e106 i 1000000 := by
  intro ax dx z
  refine ⟨ax, dx, true, ?_⟩
  refine logStep (at_11e0ea t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e0ef t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e0f1 t) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, point, h]
  rfl

theorem decrement (w : Reader) (t : Text c.base.m.mem) (lo : 0 < cx) (hi : cx ≤ 1000000) :
    PollAt st d 2 c (if w = .nonce then 0x11ea46 else 0x11e106) i r cx
      (if cx = 1 then w.failPC else if w = .nonce then 0x11ea4f else 0x11e0f8) i (cx-1) := by
  intro ax dx z
  have v : (cx + 2^32 - 1) % 2^32 = cx - 1 := by omega
  have flag : (cx - 1 == 0) = decide (cx = 1) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    omega
  refine ⟨ax, dx, decide (cx = 1), ?_⟩
  cases w
  · refine logStep (at_11ea46 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ea49 t) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, v, flag, decide_eq_true_eq]
    split <;> rfl
  · refine logStep (at_11e106 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e109 t) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, v, flag, decide_eq_true_eq]
    split <;> rfl

#print axioms limit
#print axioms mode
#print axioms decrement

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
