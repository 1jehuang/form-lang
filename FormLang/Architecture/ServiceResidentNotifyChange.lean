import FormLang.Architecture.ServiceResidentNotifyRow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z}

/-- Replay a completed selector cycle using only the status reads it consumed. -/
theorem rebase (r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z) {m s y}
    (h : Advance.Cycle r.visit u w m (.scan s (Advance.finish gs y))) {alt : Status}
    (eq : ∀ q, a.first ≤ q → q < s.reads → alt q = u q) :
    Advance.Cycle r.visit alt w m (.scan s (Advance.finish gs y)) := by
  obtain ⟨path, done⟩ := h.execute false (fun _ => none)
  obtain ⟨view, cut⟩ := (h.cut path).2.2.1
  have seen := cut.seen
  rw [Advance.snapshot] at seen
  cases Option.some.inj seen
  exact (r.visit.observed false (fun _ => none)).mpr
    ⟨cut.replay alt w _ eq (fun _ _ _ => rfl), done⟩

#print axioms rebase

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
