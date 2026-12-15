import FormLang.Architecture.ServicePilotFaultLive

/-! Tenant observations under the projected failure tail, not timing or device behavior. -/
namespace FormLang.Architecture.ServicePilotFaultIsolation
open Backend.X64 BootInterrupt
open Sys.X86Trap (St)
open Sys.KBootPages (privateByte)
open ServicePilotFaultLive (Refusal)
open ServicePilotStackResidue (Reach)
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServicePilotFailureTail (report)
open ServicePilotTickFailTail (run)

variable {x f z : XSt} {v : St} {credit err : Nat} {gf : Nat → Nat}

theorem scrub (r : Refusal x f v credit err gf z) (s : Status) (j : Nat) :
    (∀ t p, privateByte t p → bytes (run z s j).out p = 0) ∧
    (∀ p, 0x200000 ≤ p → p < 0x201000 → bytes (run z s j).out p = bytes x p) ∧
    (∀ t p, Reach t p → bytes z p = bytes x p) := by
  have pre : ∀ t p, Reach t p → bytes z p = bytes x p := by
    intro t p hp
    have aligned : Reach t (cell p) := by
      cases t <;> simp only [Reach, privateByte, Sys.KBootPages.root, cell] at hp ⊢ <;> omega
    simp only [bytes, Scrub.Low.byte, r.footprint.reach aligned]
  have tail := r.refused.fail s j
  refine ⟨?_, ?_, pre⟩
  · intro t p hp
    apply tail.cleared
    cases t <;> simp only [ServicePilotFinalScan.Inside, privateByte, Sys.KBootPages.root] at hp ⊢ <;> omega
  · intro p lo hi
    exact (tail.outside p (by unfold ServicePilotFinalScan.Inside; omega)).trans
      (pre .a p (.inl ⟨lo, hi⟩))

variable {x' f' z' : XSt} {v' : St} {credit' err' : Nat} {gf' : Nat → Nat}

theorem agree (r : Refusal x f v credit err gf z) (r' : Refusal x' f' v' credit' err' gf' z')
    (s : Status) (j : Nat) (shared : ∀ p, 0x200000 ≤ p → p < 0x201000 → bytes x p = bytes x' p) :
    (∀ t p, Reach t p → bytes (run z s j).out p = bytes (run z' s j).out p) ∧
    (run z s j).reads = (run z' s j).reads ∧
    (report z s j).emitted = (report z' s j).emitted ∧
    (run z s j).status = 17 ∧ (run z' s j).status = 17 ∧
    ∀ q, q < 16 → (run z s j).out.r q = (run z' s j).out.r q := by
  have a := r.refused.fail s j
  have b := r'.refused.fail s j
  have same : report z s j = report z' s j := by
    simp only [report, ServicePilotReceiptHeader.diagnostic, ServicePilotReceiptHeader.loaded_eq,
      ServicePilotReceiptHeader.failure]
  refine ⟨?_, ?_, by rw [same], a.status, b.status, ?_⟩
  · obtain ⟨zero, text, _⟩ := scrub r s j
    obtain ⟨zero', text', _⟩ := scrub r' s j
    rintro t p (⟨lo, hi⟩ | hp)
    · rw [text p lo hi, text' p lo hi, shared p lo hi]
    · rw [zero t p hp, zero' t p hp]
  · rw [← a.reads, ← b.reads, same]
  · intro q hq
    rw [a.registers q hq, b.registers q hq]

#print axioms scrub
#print axioms agree
end FormLang.Architecture.ServicePilotFaultIsolation
