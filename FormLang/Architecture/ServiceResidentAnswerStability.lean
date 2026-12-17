import FormLang.Architecture.ServiceResidentAnswerPublication

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- Every successful cut of the fixed resident projection, including the final increment. -/
theorem Publication.stable {b e v k u} (p : Publication b e v)
    (r : run k (entry e.response b) = some u) :
    Code u.cpu.m.mem ∧
    (∀ q, q ≠ 0 → q ≠ 2 → q ≠ 6 → q ≠ 8 → u.cpu.r q = b.r q) ∧
    (∀ a, a ≠ 0x11b400 → (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → u.cpu.m.mem a = b.m.mem a) := by
  have path := ((p.first k).2.2 u r).1
  have small := p.initial.small
  have regs := path.regs
  have keep := path.keep
  rw [entry_cpu] at regs keep
  refine ⟨path.code small (by rw [entry_cpu]; exact p.initial.code), regs, ?_⟩
  intro a ser outside
  apply keep a ser
  intro j lo hi
  unfold base at lo hi
  unfold cell
  omega

theorem Publication.fresh {ram b e v k u} (p : Publication b e v)
    (r : run k (entry e.response b) = some u) (h : Preemption.Fresh ram b) :
    Preemption.Fresh ram u.cpu := by
  apply h.transport
  intro a region
  exact (p.stable r).2.2 a (by omega) (by omega)

#print axioms Publication.stable
#print axioms Publication.fresh

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
