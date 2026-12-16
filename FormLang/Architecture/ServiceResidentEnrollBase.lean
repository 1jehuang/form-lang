import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentEnrollAttach
import FormLang.Architecture.ServiceResidentNonceReport

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- At the projected mask frame, only the bank needs initial BSS zeroes. -/
theorem received {ram cpu plan x p u st d i j n v} (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) (r : Nonce.Result (Prime.arrive x p) u st d i j true 8 n v) :
    let c := (start v).toCore
    Frame x p {c with sp := 0x11af90, di := 0x11afcc} ∧ c.bp = x.r 5 % W64 ∧
    c.base.m.mem 0x11b408 = n ∧
    (∀ a, 0x11b800 ≤ a → a < 0x11b900 → c.base.m.mem a = 0) := by
  have reg (q : Nat) : v.base.r q = (Prime.arrive x p).r q := by
    rw [r.base, ServiceResidentPacked.write_regs]
  have same (a : Nat) (ne : a ≠ 0x11b408) : v.base.m.mem a = p.mem a := by
    rw [r.base, Nonce.outside _ (by simp [putLE_length]) a ne]
    rfl
  refine ⟨⟨⟨reg 3, reg 12, reg 13, reg 14, reg 15⟩, rfl, fun a h => same a h.2.2.1,
    (attached boot set).move (fun a h => same a (by omega))⟩, reg 5,
    Nonce.live_word boot set r rfl, ?_⟩
  obtain ⟨w, cut⟩ := set.cuts 1419 (Nat.le_refl _)
  have eq := Option.some.inj (cut.taken.symm.trans set.actual)
  subst w
  intro a lo hi
  exact (same a (by omega)).trans ((cut.frame a (by unfold Prime.Allowed Scheduler.GP; omega)).trans
    ((boot.armed.high a (by omega)).trans
      (ServiceResidentImage.bss resident_image ram a 8 (by omega) (by omega))))

#print axioms received
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
