import FormLang.Architecture.ServiceResidentIssueSettle
import FormLang.Architecture.ServiceResidentSanitized

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Controller

private theorem keepStage {x y : XSt} (st : CleanStage x)
    (mem : ∀ a, 0x11b900 ≤ a → a < 0x11c100 → y.m.mem a = x.m.mem a) : CleanStage y := by
  intro a lo hi
  rw [← st a lo hi, byte, byte, mem _ (by unfold cell; omega) (by unfold cell; omega)]

private theorem Service.clean {ram w d c r b j} (p : Service ram w d c r b j)
    (skip : CleanStage w) (paid : ∀ q, c = .run q → CleanStage b) : CleanStage b := by
  cases p with
  | reject | cancel => exact skip
  | invoke _ _ _ => exact paid _ rfl

/-- Publication from the completed call in the fixed 64-bit resident projection. -/
theorem Settled.sanitized {ram f nonce n s t fs x e y w b j}
    (a : Settled ram f nonce n s t fs x e y w b j) (stage : CleanStage x) :
    Sanitized ram e fs (publish b e.frame.owner) := by
  have clean : CleanStage b := by
    refine a.service.clean (keepStage stage ?_) (fun q h => (a.post.erasure q h).2.1)
    intro u lo hi
    exact (a.issue.mirror u (by omega) (by omega)).trans
      (Admission.frame x a.issue.parsed.row.owner u (.inr lo))
  obtain ⟨_, _, d⟩ := a.projected
  have pending : Intake.Pending b (e.frame :: fs) :=
    d.before.pending.transport fun u lo _ => a.post.slots u lo
  have mem (u : Nat) (ne : u ≠ 0x11b400) (away : u < 0x11c100 ∨ 0x11d1f0 ≤ u) :=
    (a.output.frame u ne).trans (a.clearSlot.keep.frame u away)
  unfold publish
  refine ⟨keepStage clean (fun u lo hi => mem u (by omega) (.inl hi)),
    a.fresh.transport (fun u hu => mem u (by omega) (by omega)),
    pending.pop.transport (fun u lo _ => a.output.frame u (by omega)), ?_⟩
  intro i hi
  rw [byte, a.output.frame _ (by unfold cell Admission.start; omega)]
  exact a.clearSlot.zero i hi

#print axioms Settled.sanitized
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
