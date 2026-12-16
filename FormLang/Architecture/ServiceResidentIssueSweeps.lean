import FormLang.Architecture.ServiceResidentIssueWords
import FormLang.Architecture.ServiceResidentIssueKept
import FormLang.Architecture.ServiceResidentIssueIntake

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

/-- Packet origin and live 64-bit account words at the same projected hit. -/
def At (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat) (x : XSt)
    (e : Sys.KResident.Entry) := Packet.Origin ram f nonce x e ∧ Words x

private theorem schedule {ram f nonce last x cs es y a k}
    (s : Gate.Serving ram f nonce last x cs es y a k) (c : Code x.m.mem) (w : Words x) :
    (∃ xs, Packet.Each (At ram f nonce) es xs) ∧ Code y.m.mem ∧ Words y := by
  induction s with
  | idle miss => exact ⟨⟨[],.nil⟩,c.frame miss.call.frame, w.frame miss.call.frame⟩
  | hit pick _ call d _ ih =>
    have pre := c.frame pick.frame
    have live := w.frame pick.frame
    obtain ⟨⟨xs,entries⟩,last⟩ := ih (pre.delivered d) (live.delivered d)
    obtain ⟨_,_,_,_,accepted⟩ := call
    exact ⟨⟨_,.cons ⟨⟨pre,⟨_,accepted⟩,⟨_,_,_,_,_,_,d⟩⟩,live⟩ entries⟩,last⟩

private theorem following {ram f h s x bs rs es z a k}
    (p : Gate.Following ram f h s x bs rs es z a k) (c : Code x.m.mem) (w : Words x) :
    (∃ xs, Packet.Each (At ram f h.nonce) es xs) ∧ Code z.m.mem ∧ Words z := by
  induction p with
  | stop _ => exact ⟨⟨[], .nil⟩, c, w⟩
  | turn ok serving _ ih =>
    obtain ⟨⟨_, first⟩, mid, live⟩ := schedule serving (Packet.receive c ok) (w.intake ok)
    obtain ⟨⟨_, rest⟩, last⟩ := ih mid live
    exact ⟨⟨_, first.append rest⟩, last⟩

theorem ordered {ram f h y b bs es u z k} (g : Gate.Across ram f h y b bs es u z k)
    (c : Code y.m.mem) (w : Words y) :
    (∃ xs, Packet.Each (At ram f h.nonce) es xs) ∧ Code z.m.mem ∧ Words z := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, serving, later, _⟩ := g
  obtain ⟨⟨_, first⟩, mid, live⟩ := schedule serving c w
  obtain ⟨⟨_, rest⟩, final⟩ := following later mid live
  exact ⟨⟨_, first.append rest⟩, final⟩

#print axioms ordered

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
