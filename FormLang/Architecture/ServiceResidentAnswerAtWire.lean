import FormLang.Architecture.ServiceResidentAnswerPublication
import FormLang.Architecture.ServiceResidentAnswerWire

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- At the pre-send frontier, the live bytes and both resident words agree
with the settled publication. This does not assert transmission. -/
theorem Publication.output {ram f nonce n s t fs x e y w b j v}
    (p : Publication b e v) (d : Issue.Settled ram f nonce n s t fs x e y w b j) :
    record v = e.bytes nonce ∧ ticket v = e.ack nonce ∧
    v.m.mem 0x11b400 = e.number ∧ v.m.mem 0x11b408 = nonce := by
  obtain ⟨r, a⟩ := wire d p.memory p.owner p.reply
  refine ⟨r, a, ?_⟩
  rw [p.memory]
  exact ⟨d.output.number, d.output.nonce⟩

theorem Publication.match_ack {ram f nonce n s t fs x e y w b j v}
    (p : Publication b e v) (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (rest : List UInt8) (more : Bool) :
    Traffic.ackTarget nonce e (ticket v ++ rest) more = if more then 0x541 else 0xb05 := by
  rw [(p.output d).2.1, Traffic.ack_match]

theorem Publication.refused_ack {ram f nonce n s t fs x e y w b j v}
    (p : Publication b e v) (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (bytes : List UInt8) (more : Bool) :
    Traffic.ackTarget nonce e bytes more = 0x77c ↔ ∀ rest, bytes ≠ ticket v ++ rest := by
  rw [(p.output d).2.1, Traffic.ack_refused]

#print axioms Publication.output
#print axioms Publication.match_ack
#print axioms Publication.refused_ack

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
