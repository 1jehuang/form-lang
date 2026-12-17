import FormLang.Architecture.ServiceResidentEchoRows

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem Rows.atIndex {ram f nonce st d j ops es xs slots ns} {i : Nat} {e}
    (r : Rows ram f nonce st d j ops es xs slots ns) (entry : es[i]? = some e) :
    ∃ x a v bank fs t n z, xs[i]? = some x ∧ slots[i]? = some a ∧ ns[i]? = some n ∧
      Receipt ram f nonce st d j ops x e a v bank fs t n z := by
  induction r generalizing i with
  | nil => simp at entry
  | cons p _ ih =>
    cases i with
    | zero =>
      simp at entry
      subst e
      exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, p⟩
    | succ i => exact ih (i := i) entry

variable {ram f nonce st d j ops x e a v bank fs t n z}

theorem Receipt.safe (p : Receipt ram f nonce st d j ops x e a v bank fs t n z) {k b}
    (cut : run st d k (initial (Transmit.machine t) a.afterTX (cursor a) t.sent) = some b) :
    Controller.Sanitized ram e fs (machine b) ∧ Admission.Holds bank (machine b) ∧
    b.sent = a.out ++ e.bytes nonce ∧
    (∀ q, ¬ Scratch q → (machine b).m.mem q = (Transmit.machine t).m.mem q) ∧
    (∀ q, q ≠ 0x11afcb → q/8*8 = 0x11afc8 → byte (machine b) q = byte (Transmit.machine t) q) := by
  have path := ((p.ack.first k).2.2 b cut).1
  obtain ⟨_, _, _, _, clean, holds⟩ := prepared p.sent
  obtain ⟨s, h, wire⟩ := path.clean clean holds
  exact ⟨s, h, wire.trans p.sent.wire, path.frame.2.2⟩

#print axioms Rows.atIndex
#print axioms Receipt.safe

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
