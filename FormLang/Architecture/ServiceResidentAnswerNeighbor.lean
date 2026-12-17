import FormLang.Architecture.ServiceResidentAnswerPrefix

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- Adjacent records may share a word, so isolation is bytewise. -/
theorem Publication.other {b e v k u} (p : Publication b e v)
    (r : run k (entry e.response b) = some u) (i : Nat) (hi : i < 16)
    (ne : i ≠ e.frame.owner) (d : Nat) (hd : d < 271) :
    byte u.cpu (base i+d) = byte b (base i+d) := by
  by_cases le : k ≤ delay e.response+680
  · exact away (y := u.cpu) (p.prefix_memory r le) (by omega) _ (by unfold base; omega)
  have bound := (p.first k).1.mp (by rw [r]; exact nofun)
  rw [show k = delay e.response+681 by omega] at r
  cases Option.some.inj (r.symm.trans p.path.run)
  change byte v _ = _
  unfold byte
  rw [p.memory, Controller.publish, Publish.frame _ _ (by unfold cell base; omega)]
  exact (ServiceResidentPacked.cleared b _ p.initial.small).keep.other i hi ne d hd

theorem Publication.accounts {b e v k u t} (p : Publication b e v)
    (r : run k (entry e.response b) = some u) (h : Admission.Holds t b) :
    Admission.Holds t u.cpu := by
  apply h.transport
  intro a lo high
  exact (p.stable r).2.2 a (by omega) (by omega)

#print axioms Publication.other
#print axioms Publication.accounts

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
