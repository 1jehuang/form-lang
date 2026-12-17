import FormLang.Architecture.ServiceResidentEchoSelected

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem next {ram f nonce last x cs es z xs ops a k}
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) :
    x.r 13 = 0 ↔ es = [] := by
  cases s with
  | idle _ m => exact ⟨fun _ => rfl, fun _ => (returned m.call).trans m.zero⟩
  | hit _ p _ _ _ _ _ =>
    obtain ⟨eq, bit⟩ := picked p
    constructor
    · intro h
      simp [eq, h] at bit
    · intro h; contradiction

theorem continuation {ram f nonce last x cs es z xs ops a k}
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) {e tail u more}
    (head : es = e :: tail) (cpu : xs = u :: more) :
    Scheduler.unmark (u.r 13) e.frame.owner = 0 ↔ tail = [] := by
  subst es xs
  cases s with
  | hit _ _ _ _ _ d rest => rw [← completed d]; exact next rest

theorem atIndex {ram f nonce last x cs es z xs ops a k}
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) {i e u}
    (row : es[i]? = some e) (cpu : xs[i]? = some u) :
    Scheduler.unmark (u.r 13) e.frame.owner = 0 ↔ i + 1 = es.length := by
  induction s generalizing i with
  | idle => simp at row
  | hit _ _ _ _ _ d rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at row cpu
      subst e u
      rw [← completed d, next rest]
      simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at row cpu
      simpa only [List.length_cons, Nat.succ.injEq, Nat.add_one] using ih row cpu

#print axioms next
#print axioms continuation
#print axioms atIndex
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
