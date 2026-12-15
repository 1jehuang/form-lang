import FormLang.Architecture.ServicePilotFaultTrace
import FormLang.Architecture.ServicePilotRawDenied

namespace FormLang.Architecture.ServicePilotFaultFootprint
open Backend.X64 BootInterrupt
open ServicePilotRawDenied (Outcome Outside Cell)
open ServicePilotStackResidue (Reach)
open ServicePilotDenied (TableByte frame_val)
open ServicePilotFinalScan (Inside)
open ServicePilotLiveDecode (bytes)
open ServicePilotTickFailTail (run)

/-- Compare normalized words before cleanup, but only projected bytes after it.
The CALL word directly precedes the 176-byte saved frame. -/
structure Footprint (x z : XSt) : Prop where
  reach : ∀ {t p}, Reach t p → z.m.mem p = x.m.mem p
  off : ∀ p, Outside false p → p ≠ 0x10cf48 → ¬ Cell .a p → z.m.mem p = x.m.mem p
  table : ∀ {t p}, TableByte t p → X86.Ni.Same (z.m.mem p) (x.m.mem p)
  after : ∀ s j a, ¬ Inside a → cell a ≠ current → ¬ Cell .a (cell a) →
    bytes (run z s j).out a = bytes x a
  scrub : ∀ s j p, 0x10cf48 ≤ p → p < 0x10d000 → bytes (run z s j).out p = 0

theorem footprint {x fault z : XSt} {tr : Trap}
    (a : Outcome false x.m.mem fault tr)
    (h : ServicePilotFaultTrace.Refused (install (ServicePilotContextB.sup fault) false tr) z) :
    Footprint x z := by
  have off : ∀ p, Outside false p → p ≠ 0x10cf48 → ¬ Cell .a p → z.m.mem p = x.m.mem p :=
    fun p ho ne hc => (h.unchanged ne).trans (a.unchanged p ho hc)
  refine ⟨?_, off, ?_, ?_, ?_⟩
  · intro t p hp
    refine (h.unchanged ?_).trans (a.reach hp)
    cases t <;> simp only [Reach, Sys.KBootPages.privateByte, Sys.KBootPages.root] at hp <;> omega
  · intro t p hp
    have ne : p ≠ 0x10cf48 := by
      cases t <;> simp only [TableByte, Sys.KBootPages.root] at hp <;> omega
    rw [h.unchanged ne]
    exact a.table hp
  · intro s j p hp ne hc
    unfold Inside at hp
    have bounds : cell p < 0x10cf48 ∨ 0x10d000 ≤ cell p := by unfold cell; omega
    have outside : Outside false (cell p) := by
      refine ⟨ne, ?_⟩
      rw [frame_val]
      omega
    rw [(h.fail s j).outside p hp]
    simp only [bytes, Scrub.Low.byte, off _ outside (by omega) hc]
  · intro s j p lo hi
    exact (h.fail s j).cleared p (.inl ⟨by omega, hi⟩)

end FormLang.Architecture.ServicePilotFaultFootprint
