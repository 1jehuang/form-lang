import FormLang.Architecture.ServiceResidentNotifyRow
import FormLang.Architecture.ServiceResidentNotifyIndex
import FormLang.Architecture.ServiceResidentNotifyOrder
import FormLang.Architecture.ServiceResidentNotifyDormant

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)

structure Series (ram : BootByteWalk.Bytes) (origin : XSt) (f : Controller.Inputs)
    (nonce : Nat) (st d : Status) (j : Nat) (ops : List Traffic.Op)
    (es : List Entry) (xs : List XSt) (slots : List Transmit.Slot) (ns : List Nat)
    (rs : List Round) : Prop where
  approval : Refusal.Series ram origin f nonce st d j ops es xs slots ns
  agenda : Advance.Agenda es xs (Advance.upcoming rs)
  mark : Packet.Each Present es xs
  off : Packet.Each Dormant es xs
  aligned : Aligned nonce st j ops es xs slots

theorem Series.atIndex {ram origin f nonce st d j ops es xs slots ns rs}
    (s : Series ram origin f nonce st d j ops es xs slots ns rs)
    {i : Nat} {e} (row : es[i]? = some e) :
    ∃ x a v bank fs t n z c gs tail, xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧ es.drop (i+1) = gs ++ tail ∧
      Row ram origin f nonce st d j ops x e c gs a v bank fs t n z := by
  obtain ⟨x, a, v, bank, fs, t, n, z, c, gs, tail, hx, ha, hn, hc, suffix, visit⟩ :=
    Advance.visit s.approval s.agenda row
  obtain ⟨y, hy, mark⟩ := s.mark.atIndex row
  obtain ⟨w, hw, off⟩ := s.off.atIndex row
  obtain ⟨u, b, hu, hb, due⟩ := s.aligned.atIndex row
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  obtain rfl := Option.some.inj (hx.symm.trans hw)
  obtain rfl := Option.some.inj (hx.symm.trans hu)
  obtain rfl := Option.some.inj (ha.symm.trans hb)
  exact ⟨x, a, v, bank, fs, t, n, z, c, gs, tail, hx, ha, hn, hc, suffix,
    ⟨visit, mark, off, due⟩⟩

#print axioms Series.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
