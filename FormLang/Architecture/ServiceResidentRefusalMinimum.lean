import FormLang.Architecture.ServiceResidentRefusalLive

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

private theorem cleanup {origin ram f nonce x e v bank fs st i j n}
    (a : Anchor origin x) (s : Transmit.Source ram f nonce x e v bank fs)
    (d : Status) (r : Nat) (out : List UInt8)
    (h : Traffic.Walk st i (Traffic.send (Answer.record v)) j false [] ∧
      Transmit.bill st i j false 0 = n) :
    ∃ w, Exchange origin v st d i r out (n + 20534) (.post (.scrub w (Done.last w false))) ∧
      w.reads = j ∧ w.rx = r ∧ w.sent = out := by
  obtain ⟨u, tx⟩ := Transmit.execute s.code s.small s.live h.1 out
  obtain ⟨w, recov⟩ := ((publication a s).tx tx.path).recover st d u.reads r u.sent
  refine ⟨w, ?_, recov.reads.trans tx.reads, recov.rx, ?_⟩
  · rw [← h.2]
    exact Exchange.short tx recov
  · simpa using recov.sent.trans tx.wire

theorem first_error {origin ram f nonce x e v bank fs st}
    (a : Anchor origin x) (s : Transmit.Source ram f nonce x e v bank fs)
    (d : Status) (i r : Nat) (out : List UInt8) (err : st i &&& 0x1e ≠ 0) :
    ∃ w, Exchange origin v st d i r out 20542 (.post (.scrub w (Done.last w false))) ∧
      w.reads = i+1 ∧ w.rx = r ∧ w.sent = out :=
  cleanup a s d r out (Transmit.failed v i err)

theorem silence {origin ram f nonce x e v bank fs}
    (a : Anchor origin x) (s : Transmit.Source ram f nonce x e v bank fs)
    (d : Status) (i r : Nat) (out : List UInt8) :
    ∃ w, Exchange origin v (fun _ => 0) d i r out 8020537 (.post (.scrub w (Done.last w false))) ∧
      w.reads = i+1000000 ∧ w.rx = r ∧ w.sent = out :=
  cleanup a s d r out (Transmit.timeout v i)

#print axioms first_error
#print axioms silence
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
