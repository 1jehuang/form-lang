import FormLang.Architecture.ServiceResidentRefusalBoot
import FormLang.Architecture.ServiceResidentRefusalRows
import FormLang.Architecture.ServiceResidentRefusalReceipt
import FormLang.Architecture.ServiceResidentRefusalPrefix
import FormLang.Architecture.ServiceResidentRefusalClock
import FormLang.Architecture.ServiceResidentRefusalEnd
import FormLang.Architecture.ServiceResidentRefusalObserved
import FormLang.Architecture.ServiceResidentRefusalSafe
import FormLang.Architecture.ServiceResidentRefusalMatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
/-- Keep the actual schedule and the saved frame witnesses aligned by
occurrence, including when an owner reappears later. -/
structure Series (ram : BootByteWalk.Bytes) (origin : XSt) (f : Controller.Inputs)
    (nonce : Nat) (st d : Status) (j : Nat) (ops : List Traffic.Op)
    (es : List Entry) (xs : List XSt) (slots : List Transmit.Slot) (ns : List Nat) : Prop where
  rows : Echo.Rows ram f nonce st d j ops es xs slots ns
  frames : Packet.Each (fun x _ => Anchor origin x) es xs

/-- The scheduled acknowledgment and the local response to *any* tapes
share this exact published CPU, both cursors and the prior wire history.
Alternate inputs are not asserted to reach the CPU from boot. -/
theorem Series.atIndex {ram origin f nonce st d j ops es xs slots ns}
    (s : Series ram origin f nonce st d j ops es xs slots ns) {k : Nat} {e}
    (row : es[k]? = some e) :
    ∃ x a v bank fs t n z, xs[k]? = some x ∧ slots[k]? = some a ∧ ns[k]? = some n ∧
      Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z ∧ Anchor origin x ∧
      Armed origin v ∧ Exchange origin v st d a.first (Echo.cursor a) a.out (a.cost+n) (.ack z) ∧
      ∀ u w : Status, ∃ m b, Exchange origin v u w a.first (Echo.cursor a) a.out m b ∧
        773 ≤ m ∧ m ≤ 416020912 ∧ ∀ ie g,
          run origin ie u w g m (start v a.first (Echo.cursor a) a.out) = some b ∧ Terminal b := by
  obtain ⟨x,a,v,bank,fs,t,n,z,pos,slot,cost,p⟩ := s.rows.atIndex row
  obtain ⟨x',pos',saved⟩ := s.frames.atIndex row
  cases Option.some.inj (pos.symm.trans pos')
  exact ⟨x,a,v,bank,fs,t,n,z,pos,slot,cost,p,saved,publication saved p.sent.origin,
    receipt p origin,fun u w => by
      obtain ⟨m,b,h⟩ := exchange saved p.sent.origin u w a.first (Echo.cursor a) a.out
      exact ⟨m,b,h,h.bounds.1,h.bounds.2.1,h.execute⟩⟩

#print axioms Series.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
