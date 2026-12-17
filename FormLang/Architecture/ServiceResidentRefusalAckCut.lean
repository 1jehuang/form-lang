import FormLang.Architecture.ServiceResidentRefusalView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem ack_cut {v st d i r out j ops t l p pass n z k b}
    (tx : Transmit.Outcome v st i out j true ops t)
    (rx : Echo.Outcome (Transmit.machine t) st d t.reads r t.sent l p pass n z)
    (pre : Echo.Trail st d k (Echo.initial (Transmit.machine t) t.reads r t.sent) b)
    (origin : XSt) (ie : Bool) (left : Nat) :
    Cut origin v ie st d i r out (Transmit.bill st i j true ops.length + k) left
      (ack b) ⟨b.reads,b.rx,b.sent,Echo.machine b⟩ := by
  obtain ⟨lo, hi, rlo, rhi, _, wire, _, replay⟩ := rx.cut pre.run
  obtain ⟨len, _, _, tl, th, _⟩ := tx.result
  simp only [↓reduceIte] at tl th
  have eq := tx.reads
  have start_le : i ≤ t.reads := by omega
  have bounds : l ≤ t.reads + 17000000 ∧ p ≤ r + 17 := by
    cases pass with
    | true => have h := rx.plan.time; omega
    | false => have h := rx.plan.refusal; omega
  obtain ⟨seen, wipe⟩ := ack_view b left
  refine ⟨seen, ?_, ⟨rlo, Nat.le_trans rhi bounds.2⟩, ⟨ops.length, len, wire.trans tx.wire⟩, ?_, wipe, ?_⟩
  · change i ≤ b.reads ∧ b.reads ≤ i + 52000000
    omega
  · intro a ha
    exact (pre.frame.2.2.1 a ha).trans (congrFun tx.path.frame.2.2.1 a)
  · intro u w g hs hd
    have txReplay := tx.replay u (fun q h h' => hs q h (Nat.lt_of_lt_of_le h' (eq ▸ lo)))
    have rxReplay := replay u w (fun q h => hs q (Nat.le_trans start_le h)) hd
    exact link (sending txReplay origin ie w g r) (read rxReplay origin ie g)

#print axioms ack_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
