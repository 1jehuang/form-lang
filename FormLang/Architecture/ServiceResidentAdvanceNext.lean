import FormLang.Architecture.ServiceResidentAdvancePath
import FormLang.Architecture.ServiceResidentAdvanceReissue
import FormLang.Architecture.ServiceResidentAdvanceAccount

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}

theorem Passage.next {g : Entry} (q : Passage origin x e c (g::gs) z y)
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z) :
    ∃ s t v' w b j', Admission.Holds s (Echo.machine z) ∧
      Issue.Settled ram f nonce e.number s t (gs.map Entry.frame) y g v' w b j' := by
  obtain ⟨s, t', prior, ledger, balance⟩ := q.source.funded
  obtain ⟨words, transfer⟩ := account p q.source.words
  have held := transfer s prior
  have ready : Controller.Live ram nonce e.number s (g.frame :: gs.map Entry.frame)
      (Echo.machine z) := { live p with held, pending := pending p q.source.waiting }
  have chosen : Chosen (Echo.machine z) y (remaining x e) c := q.result
  obtain ⟨u, _, hit⟩ := chosen.guard
  obtain ⟨_, owner⟩ := q.source.next
  rw [owner] at hit
  have kept : Issue.Words y := by
    apply words.keep
    intro i lo hi
    exact q.frame.keep i (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)
  obtain ⟨v', w, b, j', settled⟩ := reissue (e := e) (d := g) (ds := gs)
    (ready.transport q.frame) ⟨u, hit⟩ q.armed.code kept q.source.serial ledger balance f
  exact ⟨s, t', v', w, b, j', held, settled⟩

#print axioms Passage.next
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
