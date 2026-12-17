import FormLang.Architecture.ServiceResidentAnswerTiming
import FormLang.Architecture.ServiceResidentAnswerClean

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- Sanitation holds from the final byte store, even before the serial increment. -/
theorem Publication.early {ram fs b e v k u} (p : Publication b e v)
    (h : Controller.Sanitized ram e fs (Controller.publish b e.frame.owner))
    (r : run k (entry e.response b) = some u) (le : delay e.response + 678 ≤ k) :
    Controller.Sanitized ram e fs u.cpu := by
  by_cases cut : k ≤ delay e.response + 680
  · have mem := p.prefix_memory r cut
    rw [partialRAM, (count_full (show k - delay e.response ≤ 680 by omega)).mpr (by omega)] at mem
    have keep (a : Nat) (ne : a ≠ 0x11b400) :
        u.cpu.m.mem a = (Controller.publish b e.frame.owner).m.mem a := by
      rw [Controller.publish, Publish.frame _ a ne, mem]
      rfl
    refine ⟨?_, h.fresh.transport (fun a ha => keep a (by omega)),
      h.pending.transport (fun a lo _ => keep a (by omega)), ?_⟩
    · intro a lo hi
      rw [← h.stage a lo hi, byte, byte, keep _ (by unfold cell; omega)]
    · intro d hd
      rw [← h.slot d hd, byte, byte, keep _ (by unfold cell Admission.start; omega)]
  have bound := (p.first k).1.mp (by rw [r]; exact nofun)
  have eq : k = delay e.response + 681 := by omega
  subst k
  cases Option.some.inj (r.symm.trans p.path.run)
  exact p.sanitized h

#print axioms Publication.early

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
