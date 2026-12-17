import FormLang.Architecture.ServiceResidentAnswerNeighbor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- Staging, freshness, accounts and nonce survive every successful publication prefix. -/
theorem Publication.live {ram f nonce n s t fs x e y w b j v k u}
    (p : Publication b e v) (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (h : Controller.Sanitized ram e fs (Controller.publish b e.frame.owner))
    (r : run k (entry e.response b) = some u) :
    Controller.CleanStage u.cpu ∧ Preemption.Fresh ram u.cpu ∧
    Admission.Holds t u.cpu ∧ u.cpu.m.mem 0x11b408 = nonce := by
  have same (a : Nat) (ne : a ≠ 0x11b400) (lo : a < 0x11c100) :
      u.cpu.m.mem a = (Controller.publish b e.frame.owner).m.mem a :=
    ((p.stable r).2.2 a ne (.inl lo)).trans
      ((d.output.frame a ne).trans (d.clearSlot.keep.frame a (.inl lo))).symm
  refine ⟨?_, p.fresh r d.fresh, p.accounts r d.post.after,
    (same _ (by decide) (by decide)).trans d.output.nonce⟩
  intro a lo hi
  rw [← h.stage a lo hi, byte, byte, same _ (by unfold cell; omega) (by unfold cell; omega)]

#print axioms Publication.live

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
