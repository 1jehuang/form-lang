import FormLang.Architecture.ServiceResidentEchoRows
import FormLang.Architecture.ServiceResidentEchoFull

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows)

/-- Start at the reached TX CPU, not a reconstructed packet or fresh
stack. The receive suffix is the one justified by this slot. -/
theorem bind {ram f nonce st d j ops x e a v bank fs t}
    (s : Transmit.Sent ram f nonce st j ops x e a v bank fs t)
    (live : Enabled x e) (raw : Follows d 0 ops) :
    ∃ n z, Receipt ram f nonce st d j ops x e a v bank fs t n z := by
  obtain ⟨ready, bytes, _⟩ := prepared s
  have data := (offered s.slot raw).1
  have ack := s.slot.ack
  rw [← bytes] at data ack
  obtain ⟨n,plan⟩ := accept data ack
  obtain ⟨z,result⟩ := plan.execute ready
  exact ⟨n,z,s,live,raw,result⟩

/-- Keep chronological alignment even if two records share an owner. -/
theorem rows {ram f nonce st d j ops es xs slots}
    (sent : Transmit.Rows ram f nonce st j ops es xs slots)
    (live : Packet.Each Enabled es xs) (raw : Follows d 0 ops) :
    ∃ ns, Rows ram f nonce st d j ops es xs slots ns := by
  induction sent with
  | nil => exact ⟨[],.nil⟩
  | cons s _ ih =>
    cases live with
    | cons flag tail =>
      obtain ⟨n,_,r⟩ := bind s flag raw
      obtain ⟨ns,rest⟩ := ih tail
      exact ⟨n::ns,.cons r rest⟩

/-- No per-reply split, post-TX input cursor, or availability premise.
The offered receive stream is the one already used at launch. -/
theorem scheduled {ram origin f h b bs t u n st j y v z rs xs a k slots}
    (r : Issue.Result ram origin f h b bs t u n st j y v z rs xs a k)
    (pick : Submit.Picked h b y v)
    (run : Sys.KResident.Session t.input t.output h (b::bs) t.entries u)
    (sent : Transmit.Rows ram f h.nonce st j (Traffic.schedule h (b::bs)) t.entries xs slots)
    (tail : Status) :
    ∃ ns, Rows ram f h.nonce st (ServiceResident.Grant.offered t.input tail) j
      (Traffic.schedule h (b::bs)) t.entries xs slots ns :=
  rows sent (enabled r pick run) (offered_trace run tail)

#print axioms bind
#print axioms rows
#print axioms scheduled

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
