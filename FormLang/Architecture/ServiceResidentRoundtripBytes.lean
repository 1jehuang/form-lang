import FormLang.Architecture.ServiceResidentRoundtripTurn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s : S} {u w : Status} {irq : Mask.Supply}
variable {k m : Nat} {rows : List Row} {dst : Result}

private theorem Admit.io (a : Admit origin u w irq p k m s) :
    s.sent = p.io.sent ++ Notify.payload p.count ∧ s.rx = p.io.rx + 2 ∧ p.io.reads < s.reads := by
  cases a with
  | search sent pick _ =>
    cases sent with
    | sent tx =>
      refine ⟨?_, by rw [pick.branch.count, tx.rx], ?_⟩
      · rw [pick.mask.path.effect.2.2.1, tx.sent, ((Notify.bound tx.walk).1 rfl).1]
        simp [Traffic.send, Function.comp_def, Traffic.Op.byte]
      · have := (Transmit.sent tx.walk).2.2.1
        have := tx.reads
        have := pick.low
        have := pick.high
        omega

theorem Turn.transcript (r : Turn ram origin h f u w irq p rows k m dst) (e : dst = .next q) :
    q.io.sent = p.io.sent ++ Notify.payload p.count ++ (rows.flatMap fun r => r.entry.bytes h.nonce) ∧
    p.io.rx + 2 + 17*rows.length ≤ q.io.rx ∧ p.io.reads < q.io.reads := by
  subst dst
  cases r with
  | served input run last =>
    cases last with
    | drained =>
      obtain ⟨sent, rx, reads⟩ := input.io
      have len := run.path.volume.2.1 _ _ _ rfl
      have entries := run.path.prefix.1
      rw [len, List.take_length] at entries
      obtain ⟨data, cursor, lower, _⟩ := run.path.channels rfl
      obtain ⟨rd, pos, bytesOut⟩ := run.loaded.scan.reads
      simp only [Repeat.channels, rd, pos, bytesOut, sent, rx] at data cursor lower
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [← entries, List.flatMap_map] at data
        exact data
      · rw [cursor, len]; omega
      · have := run.loaded.charge.1
        omega

#print axioms Turn.transcript

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
