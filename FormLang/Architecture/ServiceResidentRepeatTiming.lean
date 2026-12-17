import FormLang.Architecture.ServiceResidentRepeatHistory

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

theorem authorized {ram origin f h b bs t after book st j y v z rs xs a k d ops slots ns}
    (result : Issue.Result ram origin f h b bs t after book st j y v z rs xs a k)
    (series : Permit.Series ram origin f h.nonce h.enabled st d j ops t.entries xs slots ns rs)
    {i : Nat} {e} (row : t.entries[i]? = some e) :
    ∃ x a pub bank fs p n endAt c gs tail, xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧ t.entries.drop (i+1) = gs ++ tail ∧
      Notify.Row ram origin f h.nonce st d j ops x e c gs a pub bank fs p n endAt ∧
      Renew.Literal x.m.mem ∧ Permit.Has h.enabled x e ∧ Within x e := by
  obtain ⟨x, slot, pub, bank, fs, p, n, endAt, c, gs, tail, hx, ha, hn, hc, more, notify, lit, ok⟩ :=
    Permit.Series.atIndex series row
  obtain ⟨_, eq, credit⟩ := Packet.Each.atIndex (history result) row
  cases Option.some.inj (eq.symm.trans hx)
  exact ⟨x, slot, pub, bank, fs, p, n, endAt, c, gs, tail, hx, ha, hn, hc, more, notify, lit, ok, credit⟩

#print axioms authorized

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
